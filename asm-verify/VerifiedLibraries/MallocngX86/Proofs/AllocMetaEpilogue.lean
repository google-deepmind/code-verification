/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MallocngX86.Proofs.AllocMetaSpecs

import ProofLib.X86.Sep.Tactics
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.Mallocng.Proofs.Pure.AllocMetaPure
import VerifiedLibraries.MallocngX86.Proofs.AllocMetaSteps

/-!
# Shared Epilogue & Tail Proofs for `__malloc_alloc_meta` (`AllocMetaEpilogue`)

Proves `allocMeta_ret_27b`, `allocMeta_epilogue_*`, `allocMeta_tail_257`, and
`ptsToUninit_fresh_metaAreas` so `AllocMetaLink`, `AllocMetaMmap`, and `AllocMetaBrk`
compile in parallel.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MallocngX86.AllocMetaSlow

open AtomSep (Dfrac VaGranularity)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MallocngX86
open VerifiedLibraries.MallocngX86.AllocMetaSteps
open scoped X86.SepNotation

/-! ## 1. Shared Link Hypotheses, Saved Stack Frame, & Target Postcondition -/

/-- Single-step bind keeping persistent `codeAt` fixed at the head so `sep_perm` never duplicates `codeAt`. -/
theorem step_bind {cfg : RunCfg} {pc nextPc : BitVec 64} {C P Q R F Rest : X86.SepProp}
    {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    (hcode : C ⊢ P)
    (hstep : X86.Reaches cfg pc (P ∗ R) (fun pc' => ⌜pc' = nextPc⌝ ∗ Q))
    (hrest : Rest ⊢ (R ∗ F))
    (hcont : X86.Reaches cfg nextPc (C ∗ Q ∗ F) post) :
    X86.Reaches cfg pc (C ∗ Rest) post :=
  AllocMetaSteps.step_bind hcode hstep (X86.sepConj_mono_right _ hrest) hcont

theorem allocMetaRegsWf_after_sysv6 {rb0 rb rbOut : X86Regs}
    (hwf : AllocMetaRegsWf rb0 rb)
    (hpres : SysvPreserved sysv6Cc (rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)) rbOut) :
    AllocMetaRegsWf rb0 rbOut ∧
    rbOut.readReg64 .rbx = rb.readReg64 .rbx ∧
    rbOut.readReg64 .rbp = rb.readReg64 .rbp ∧
    rbOut.readReg64 .r12 = rb.readReg64 .r12 := by
  rcases hwf with ⟨hrsp, hr13, hr14, hr15, hdf, hdf0⟩
  have hrsp' := hpres.rsp_eq
  have hdf' := hpres.df_eq
  obtain ⟨hrbx, hrbp, hr12, hr13', hr14', hr15'⟩ := hpres.sysv_gprs (id := ccSysv6) rfl
  have h1 : (rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)).readReg64 .rsp + 8#64 =
      rb.readReg64 .rsp := by
    rw [readReg64_writeReg64_self, BitVec.sub_add_cancel]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hdf0⟩, ?_, ?_, ?_⟩
  · rw [hrsp', h1, hrsp]
  · rw [hr13', readReg64_writeReg64_of_ne _ (by decide +kernel)]; exact hr13
  · rw [hr14', readReg64_writeReg64_of_ne _ (by decide +kernel)]; exact hr14
  · rw [hr15', readReg64_writeReg64_of_ne _ (by decide +kernel)]; exact hr15
  · rw [hdf']; exact hdf
  · rw [hrbx, readReg64_writeReg64_of_ne _ (by decide +kernel)]
  · rw [hrbp, readReg64_writeReg64_of_ne _ (by decide +kernel)]
  · rw [hr12, readReg64_writeReg64_of_ne _ (by decide +kernel)]

theorem allocMetaRegsWf_after_syscall {rb0 rb : X86Regs} {rcx' r11' ret : BitVec 64}
    (hwf : AllocMetaRegsWf rb0 rb) :
    AllocMetaRegsWf rb0 (X86.Reaches.afterSyscallRegs rb rcx' r11' ret) ∧
    (X86.Reaches.afterSyscallRegs rb rcx' r11' ret).readReg64 .rax = ret ∧
    (X86.Reaches.afterSyscallRegs rb rcx' r11' ret).readReg64 .rbx = rb.readReg64 .rbx ∧
    (X86.Reaches.afterSyscallRegs rb rcx' r11' ret).readReg64 .rbp = rb.readReg64 .rbp ∧
    (X86.Reaches.afterSyscallRegs rb rcx' r11' ret).readReg64 .r12 = rb.readReg64 .r12 ∧
    (X86.Reaches.afterSyscallRegs rb rcx' r11' ret).readReg64 .rdx = rb.readReg64 .rdx := by
  rcases hwf with ⟨hrsp, hr13, hr14, hr15, hdf, hdf0⟩
  refine ⟨⟨hrsp, hr13, hr14, hr15, hdf, hdf0⟩, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. Relocation Extraction Helpers for `malloc_alloc_metaAtom` -/

theorem malloc_alloc_metaAtom_id_eq : malloc_alloc_metaAtom.id = malloc_alloc_metaAtomId := rfl

abbrev ripRelAddr (b0 b1 b2 b3 : BitVec 8) : MemAddr :=
  { seg := .none, base := none, index := none,
    disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64,
    ripRel := true, addr32 := false }

theorem malloc_alloc_metaAtom_notTlsPaired (r : RelocSite) :
    notTlsPaired malloc_alloc_metaAtom.relocs r := by
  have hall : malloc_alloc_metaAtom.relocs.all (fun r1 => r1.kind != .tlsgd && r1.kind != .tlsld) = true := by
    decide
  intro r1 hr1
  have h1 := List.all_eq_true.mp hall r1 hr1
  simp only [Bool.and_eq_true, bne_iff_ne] at h1
  exact ⟨fun h => absurd h h1.1, fun h => absurd h h1.2⟩

theorem allocMeta_reloc_ctx {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    {off relocOff len : Nat} {addend : Int} {pfx sfx : List (BitVec 8)}
    (hrel : ({ offset := relocOff, kind := .pc32, target := .sym "__malloc_context" false, addend := addend } : RelocSite) ∈
      malloc_alloc_metaAtom.relocs)
    (hlo : off ≤ relocOff) (hhi : relocOff + 4 ≤ off + len)
    (hbound : off + len ≤ malloc_alloc_metaAtom.bytes.length)
    (hnoPfx : sliceHasNoReloc malloc_alloc_metaAtom.relocs off (relocOff - off) = true)
    (hnoSfx : sliceHasNoReloc malloc_alloc_metaAtom.relocs (relocOff + 4) (off + len - (relocOff + 4)) = true)
    (hpfx : (malloc_alloc_metaAtom.bytes.drop off).take (relocOff - off) = pfx)
    (hsfx : (malloc_alloc_metaAtom.bytes.drop (relocOff + 4)).take (off + len - (relocOff + 4)) = sfx) :
    ∃ b0 b1 b2 b3 : BitVec 8,
      (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ⊢
        X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId + BitVec.ofNat 64 off)
          (pfx ++ [b0, b1, b2, b3] ++ sfx)) ∧
      (pl.atomAddr malloc_alloc_metaAtomId + BitVec.ofNat 64 (off + len)) +
          (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
        pl.atomAddr malloc_contextAtomId +
          BitVec.ofInt 64 (addend + (((off + len : Nat) : Int) - (relocOff : Int))) := by
  have h := extract_pc32_plt32_insn hreal hrel rfl (Or.inl rfl)
    (malloc_alloc_metaAtom_notTlsPaired _) hLh.ndef_ctx
    hlo hhi hbound hnoPfx hnoSfx hpfx hsfx
  rcases h with ⟨b0, b1, b2, b3, hcode, haddr⟩
  rw [malloc_alloc_metaAtom_id_eq] at hcode haddr
  refine ⟨b0, b1, b2, b3, hcode, ?_⟩
  simpa [LinkPlacement.targetBase, hPl.sym_malloc_context] using haddr

theorem allocMeta_reloc_call {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    {off relocOff : Nat} {symName : String}
    (hdef : pl.isUndefWeakTarget (.sym symName false) = false)
    (hrel : ({ offset := relocOff, kind := .plt32, target := .sym symName false, addend := -4 } : RelocSite) ∈
      malloc_alloc_metaAtom.relocs)
    (hroff : relocOff = off + 1)
    (hbound : off + 5 ≤ malloc_alloc_metaAtom.bytes.length)
    (hnoPfx : sliceHasNoReloc malloc_alloc_metaAtom.relocs off 1 = true)
    (hnoSfx : sliceHasNoReloc malloc_alloc_metaAtom.relocs (off + 5) 0 = true)
    (hpfx : (malloc_alloc_metaAtom.bytes.drop off).take 1 = [0xe8#8]) :
    ∃ b0 b1 b2 b3 : BitVec 8,
      (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ⊢
        X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId + BitVec.ofNat 64 off)
          [0xe8#8, b0, b1, b2, b3]) ∧
      (pl.atomAddr malloc_alloc_metaAtomId + BitVec.ofNat 64 off) + 5#64 +
          (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
        pl.symAddr symName := by
  subst hroff
  have h := extract_pc32_plt32_insn (off := off) (relocOff := off + 1) (len := 5)
    (pfx := [0xe8#8]) (sfx := []) hreal hrel rfl (Or.inr rfl)
    (malloc_alloc_metaAtom_notTlsPaired _) hdef
    (by omega) (by omega) hbound (by simpa using hnoPfx) (by simpa using hnoSfx)
    (by simpa using hpfx) (by simp)
  rcases h with ⟨b0, b1, b2, b3, hcode, haddr⟩
  rw [malloc_alloc_metaAtom_id_eq] at hcode haddr
  refine ⟨b0, b1, b2, b3, by simpa using hcode, ?_⟩
  have h1 : (-4 : Int) + (((off + 5 : Nat) : Int) - ((off + 1 : Nat) : Int)) = 0 := by omega
  rw [h1] at haddr
  have h2 : pl.atomAddr malloc_alloc_metaAtomId + BitVec.ofNat 64 (off + 5) =
      (pl.atomAddr malloc_alloc_metaAtomId + BitVec.ofNat 64 off) + 5#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [h2] at haddr
  simpa [LinkPlacement.targetBase, BitVec.add_zero] using haddr

theorem allocMeta_noReloc {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off len : Nat} {bs : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hbound : off + len ≤ malloc_alloc_metaAtom.bytes.length)
    (hnoRel : sliceHasNoReloc malloc_alloc_metaAtom.relocs off len = true)
    (hbs : (malloc_alloc_metaAtom.bytes.drop off).take len = bs) :
    X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ⊢
      X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId + BitVec.ofNat 64 off) bs := by
  simpa only [malloc_alloc_metaAtom_id_eq] using extract_noReloc_code hreal hbound hnoRel hbs

/-! ## 3. Shared Epilogue (`0x27b..0x286`, `0x26a..0x286`) & `avail_meta` Tail (`0x257..0x26a`) -/

private theorem allocMeta_reclaim_frame {rsp0 : BitVec 64} {cap : Nat}
    {savedRbx savedRbp savedR12 : BitVec 64}
    (hcap40 : 40 ≤ cap) (hcap264 : cap ≤ 2 ^ 64) :
    (X86.ptsToUninit (rsp0 - 40#64) 16 ∗
     X86.ptsToU64 (rsp0 - 24#64) .full savedRbx ∗
     X86.ptsToU64 (rsp0 - 16#64) .full savedRbp ∗
     X86.ptsToU64 (rsp0 - 8#64) .full savedR12 ∗
     X86.stackBytes (rsp0 - 40#64) (cap - 40)) ⊢
      |==> X86.stackBytes rsp0 cap := by
  have h40 : X86.ptsToUninit (rsp0 - 40#64) 40 =
      (X86.ptsToUninit (rsp0 - 40#64) 16 ∗
       X86.ptsToUninit (rsp0 - 24#64) 8 ∗
       X86.ptsToUninit (rsp0 - 16#64) 8 ∗
       X86.ptsToUninit (rsp0 - 8#64) 8) := by
    have h1 := X86.ptsToUninit_add (addr := rsp0 - 40#64) (n := 16) (m := 24) (by decide +kernel)
    have h2 := X86.ptsToUninit_add (addr := rsp0 - 24#64) (n := 8) (m := 16) (by decide +kernel)
    have h3 := X86.ptsToUninit_add (addr := rsp0 - 16#64) (n := 8) (m := 8) (by decide +kernel)
    have ha1 : rsp0 - 40#64 + 16#64 = rsp0 - 24#64 := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl
    have ha2 : rsp0 - 24#64 + 8#64 = rsp0 - 16#64 := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl
    have ha3 : rsp0 - 16#64 + 8#64 = rsp0 - 8#64 := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl
    rw [ha1] at h1; rw [ha2] at h2; rw [ha3] at h3
    rw [show (40 : Nat) = 16 + 24 from rfl, h1, show (24 : Nat) = 8 + 16 from rfl, h2,
        show (16 : Nat) = 8 + 8 from rfl, h3]
  have hsplit := X86.stackBytes_split_eq (rsp := rsp0) (cap := cap) (frame := 40) hcap40 hcap264
  have hToU : ∀ a v, X86.ptsToU64 a .full v ⊢ |==> X86.ptsToUninit a 8 := fun a v => by
    unfold X86.ptsToU64
    simpa [AsmCore.leBytes64] using X86.ptsTo_to_uninit (addr := a) (bs := AsmCore.leBytes64 v)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsToU64 (rsp0 - 24#64) .full savedRbx ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (hToU _ _)) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
  refine X86.bupd_bind (X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsToU64 (rsp0 - 16#64) .full savedRbp ∗ _)) ?_)
  refine X86.Entails.trans (X86.sepConj_mono_left _ (hToU _ _)) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
  refine X86.bupd_bind (X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsToU64 (rsp0 - 8#64) .full savedR12 ∗ _)) ?_)
  refine X86.Entails.trans (X86.sepConj_mono_left _ (hToU _ _)) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
  refine X86.bupd_mono ?_
  rw [hsplit, h40]
  sep_perm

/-- Eliminate an existential register post-state directly under `codeAt ∗ (∃ₛ x, P x) ∗ F`. -/
theorem reaches_step_exists_elim {cfg : RunCfg} {pc : BitVec 64}
    {α : Type} {C F : X86.SepProp} {P : α → X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (h : ∀ x, X86.Reaches cfg pc (C ∗ P x ∗ F) Q) :
    X86.Reaches cfg pc (C ∗ (∃ₛ x, P x) ∗ F) Q := by
  refine X86.Reaches.mono_pre (by sep_perm : C ∗ (∃ₛ x, P x) ∗ F ⊢ (∃ₛ x, P x) ∗ (C ∗ F)) ?_
  rw [X86.sepExists_sepConj_left]
  exact X86.reaches_exists_elim fun x => X86.Reaches.mono_pre (by sep_perm) (h x)

/-- Eliminate an existential return postcondition after `step_call_sysv6`. -/
theorem reaches_call_exists_elim {cfg : RunCfg} {pc : BitVec 64}
    {α : Type} {A B C F : X86.SepProp} {P : α → X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (h : ∀ x, X86.Reaches cfg pc (A ∗ B ∗ C ∗ P x ∗ F) Q) :
    X86.Reaches cfg pc (A ∗ B ∗ C ∗ (∃ₛ x, P x) ∗ F) Q := by
  refine X86.Reaches.mono_pre
    (by sep_perm : A ∗ B ∗ C ∗ (∃ₛ x, P x) ∗ F ⊢ (∃ₛ x, P x) ∗ (A ∗ B ∗ C ∗ F)) ?_
  rw [X86.sepExists_sepConj_left]
  exact X86.reaches_exists_elim fun x => X86.Reaches.mono_pre (by sep_perm) (h x)

/-- Eliminate a pure proposition directly under `codeAt ∗ (⌜φ⌝ ∗ P) ∗ F`. -/
theorem reaches_step_pure_elim {cfg : RunCfg} {pc : BitVec 64}
    {φ : Prop} {C P F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (h : φ → X86.Reaches cfg pc (C ∗ P ∗ F) Q) :
    X86.Reaches cfg pc (C ∗ (⌜φ⌝ ∗ P) ∗ F) Q := by
  refine X86.Reaches.mono_pre (by sep_perm : C ∗ (⌜φ⌝ ∗ P) ∗ F ⊢ ⌜φ⌝ ∗ (C ∗ P ∗ F)) ?_
  exact X86.reaches_pure_elim h

/-- Named projections of `Pure.MallocngStateInv` used across `__malloc_alloc_meta`. -/
theorem inv_allocMeta_facts {st : Pure.MallocngState} (hInv : Pure.MallocngStateInv st) :
    st.initDone ≤ 1 ∧
    st.metaAllocShift ≤ 35 ∧
    (0 < st.availMetaAreas →
      st.availMetaAreaBrk.toNat % 4096 = 0 ∧
      Pure.PURE_MMAP_MIN_ADDR ≤ st.availMetaAreaBrk.toNat ∧
      st.availMetaAreaBrk.toNat + 4096 * st.availMetaAreas ≤ Pure.PURE_USER_VA_LIMIT) ∧
    Pure.PURE_MMAP_MIN_ADDR ≤ st.brkStart.toNat ∧
    st.brkStart.toNat ≤ st.brkCur.toNat ∧
    st.brkCur.toNat ≤ st.brkStart.toNat + 8192 + 4096 * st.metaAreas.length ∧
    (st.ctxBrk = 0#64 → st.metaAreas = [] ∧ st.availMetaAreas = 0 ∧ st.brkCur = st.brkStart) ∧
    (st.ctxBrk ≠ 0#64 ∧ st.ctxBrk ≠ -1#64 → st.ctxBrk = st.brkCur ∧ st.ctxBrk.toNat % 4096 = 0) ∧
    (st.metaAreas = [] ↔ st.metaAreaTail = 0#64) ∧
    (∀ ma, st.metaAreas.getLast? = some ma → ma.base = st.metaAreaTail ∧ ma.next = 0#64) := by
  rcases hInv with ⟨hinit, _, _, hsh, _, _, _, _, _, _, havA, hbmin, _, hbge, hble, hcz, hceq, hnil, hlast, _⟩
  exact ⟨hinit, hsh, havA, hbmin, hbge, hble, hcz, hceq, hnil, hlast⟩

/-- Writing `al` reads back `v` via `readReg8 .al`. -/
theorem readReg8_al_writeReg8_al (rb : X86Regs) (v : BitVec 8) :
    (rb.writeReg8 .al v).readReg8 .al = v := by
  have hwf : rb.writeReg8 .al v =
      rb.writeReg64 .rax ((rb.readReg64 .rax &&& ~~~0xff#64) ||| v.zeroExtend 64) := by
    unfold X86Regs.writeReg8; rfl
  rw [hwf]
  change ((rb.writeReg64 .rax ((rb.readReg64 .rax &&& ~~~0xff#64) ||| v.zeroExtend 64)).readReg64 .rax).truncate 8 = v
  rw [readReg64_writeReg64_self]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

/-- `setRFlags` preserves all 64-bit GPRs. -/
theorem readReg64_setRFlags (rb : X86Regs) (rf : RFlags) (r : Reg64) :
    (rb.setRFlags rf).readReg64 r = rb.readReg64 r := rfl

/-- `setRFlags` preserves `regs`. -/
theorem regs_setRFlags (rb : X86Regs) (rf : RFlags) :
    (rb.setRFlags rf).regs = rb.regs := rfl

/-- Writing `al` preserves every 64-bit GPR other than `rax`. -/
theorem readReg64_writeReg8_al_of_ne (rb : X86Regs) (v : BitVec 8) {r : Reg64} (hne : .rax ≠ r) :
    (rb.writeReg8 .al v).readReg64 r = rb.readReg64 r := by
  have hwf : rb.writeReg8 .al v =
      rb.writeReg64 .rax ((rb.readReg64 .rax &&& ~~~0xff#64) ||| v.zeroExtend 64) := by
    unfold X86Regs.writeReg8; rfl
  rw [hwf]; exact readReg64_writeReg64_of_ne rb hne _

/-- Shared return sequence (`0x27b..0x286`): `add $0x10, %rsp; mov %r12, %rax; pop rbx/rbp/r12; ret`. -/
private theorem getLsbD_byteShift_eq (b : BitVec 8) {k i : Nat} (hk : k < 8) (hi : i < 8) :
    (b.zeroExtend 64 <<< (8 * k)).getLsbD (8 * k + i) = b.getLsbD i := by
  simp [show 8 * k + i < 64 by omega, show 8 * k ≤ 8 * k + i by omega,
    show 8 * k + i - 8 * k = i by omega, hi]

private theorem getLsbD_byteShift_ne (b : BitVec 8) {k m i : Nat} (hne : k ≠ m) (hi : i < 8) :
    (b.zeroExtend 64 <<< (8 * k)).getLsbD (8 * m + i) = false := by
  simp only [BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
  by_cases h1 : 8 * k ≤ 8 * m + i
  · by_cases h2 : 8 * m + i < 64
    · have hGe : 8 ≤ 8 * m + i - 8 * k := by omega
      have hFalse : b.getLsbD (8 * m + i - 8 * k) = false := by
        simp only [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide +kernel) hGe))
      simp [h2, hFalse]
    · simp [h2]
  · simp [h1]

private theorem leBytes64_of_list8 (bs : List (BitVec 8)) (hLen : bs.length = 8) :
    ∃ v : BitVec 64, AsmCore.leBytes64 v = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hLen)
  let v : BitVec 64 :=
    (b0.zeroExtend 64 <<< (8 * 0)) ||| (b1.zeroExtend 64 <<< (8 * 1)) |||
    (b2.zeroExtend 64 <<< (8 * 2)) ||| (b3.zeroExtend 64 <<< (8 * 3)) |||
    (b4.zeroExtend 64 <<< (8 * 4)) ||| (b5.zeroExtend 64 <<< (8 * 5)) |||
    (b6.zeroExtend 64 <<< (8 * 6)) ||| (b7.zeroExtend 64 <<< (8 * 7))
  refine ⟨v, ?_⟩
  simp only [AsmCore.leBytes64, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb']; simp only [hi, decide_true, Bool.true_and]
    change v.getLsbD (8 * 0 + i) = b0.getLsbD i
    simp only [v, BitVec.getLsbD_or,
      getLsbD_byteShift_eq b0 (k := 0) (by decide +kernel) hi,
      getLsbD_byteShift_ne b1 (k := 1) (m := 0) (by decide +kernel) hi,
      getLsbD_byteShift_ne b2 (k := 2) (m := 0) (by decide +kernel) hi,
      getLsbD_byteShift_ne b3 (k := 3) (m := 0) (by decide +kernel) hi,
      getLsbD_byteShift_ne b4 (k := 4) (m := 0) (by decide +kernel) hi,
      getLsbD_byteShift_ne b5 (k := 5) (m := 0) (by decide +kernel) hi,
      getLsbD_byteShift_ne b6 (k := 6) (m := 0) (by decide +kernel) hi,
      getLsbD_byteShift_ne b7 (k := 7) (m := 0) (by decide +kernel) hi,
      Bool.or_false]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb']; simp only [hi, decide_true, Bool.true_and]
    change v.getLsbD (8 * 1 + i) = b1.getLsbD i
    simp only [v, BitVec.getLsbD_or,
      getLsbD_byteShift_ne b0 (k := 0) (m := 1) (by decide +kernel) hi,
      getLsbD_byteShift_eq b1 (k := 1) (by decide +kernel) hi,
      getLsbD_byteShift_ne b2 (k := 2) (m := 1) (by decide +kernel) hi,
      getLsbD_byteShift_ne b3 (k := 3) (m := 1) (by decide +kernel) hi,
      getLsbD_byteShift_ne b4 (k := 4) (m := 1) (by decide +kernel) hi,
      getLsbD_byteShift_ne b5 (k := 5) (m := 1) (by decide +kernel) hi,
      getLsbD_byteShift_ne b6 (k := 6) (m := 1) (by decide +kernel) hi,
      getLsbD_byteShift_ne b7 (k := 7) (m := 1) (by decide +kernel) hi,
      Bool.or_false, Bool.false_or]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb']; simp only [hi, decide_true, Bool.true_and]
    change v.getLsbD (8 * 2 + i) = b2.getLsbD i
    simp only [v, BitVec.getLsbD_or,
      getLsbD_byteShift_ne b0 (k := 0) (m := 2) (by decide +kernel) hi,
      getLsbD_byteShift_ne b1 (k := 1) (m := 2) (by decide +kernel) hi,
      getLsbD_byteShift_eq b2 (k := 2) (by decide +kernel) hi,
      getLsbD_byteShift_ne b3 (k := 3) (m := 2) (by decide +kernel) hi,
      getLsbD_byteShift_ne b4 (k := 4) (m := 2) (by decide +kernel) hi,
      getLsbD_byteShift_ne b5 (k := 5) (m := 2) (by decide +kernel) hi,
      getLsbD_byteShift_ne b6 (k := 6) (m := 2) (by decide +kernel) hi,
      getLsbD_byteShift_ne b7 (k := 7) (m := 2) (by decide +kernel) hi,
      Bool.or_false, Bool.false_or]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb']; simp only [hi, decide_true, Bool.true_and]
    change v.getLsbD (8 * 3 + i) = b3.getLsbD i
    simp only [v, BitVec.getLsbD_or,
      getLsbD_byteShift_ne b0 (k := 0) (m := 3) (by decide +kernel) hi,
      getLsbD_byteShift_ne b1 (k := 1) (m := 3) (by decide +kernel) hi,
      getLsbD_byteShift_ne b2 (k := 2) (m := 3) (by decide +kernel) hi,
      getLsbD_byteShift_eq b3 (k := 3) (by decide +kernel) hi,
      getLsbD_byteShift_ne b4 (k := 4) (m := 3) (by decide +kernel) hi,
      getLsbD_byteShift_ne b5 (k := 5) (m := 3) (by decide +kernel) hi,
      getLsbD_byteShift_ne b6 (k := 6) (m := 3) (by decide +kernel) hi,
      getLsbD_byteShift_ne b7 (k := 7) (m := 3) (by decide +kernel) hi,
      Bool.or_false, Bool.false_or]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb']; simp only [hi, decide_true, Bool.true_and]
    change v.getLsbD (8 * 4 + i) = b4.getLsbD i
    simp only [v, BitVec.getLsbD_or,
      getLsbD_byteShift_ne b0 (k := 0) (m := 4) (by decide +kernel) hi,
      getLsbD_byteShift_ne b1 (k := 1) (m := 4) (by decide +kernel) hi,
      getLsbD_byteShift_ne b2 (k := 2) (m := 4) (by decide +kernel) hi,
      getLsbD_byteShift_ne b3 (k := 3) (m := 4) (by decide +kernel) hi,
      getLsbD_byteShift_eq b4 (k := 4) (by decide +kernel) hi,
      getLsbD_byteShift_ne b5 (k := 5) (m := 4) (by decide +kernel) hi,
      getLsbD_byteShift_ne b6 (k := 6) (m := 4) (by decide +kernel) hi,
      getLsbD_byteShift_ne b7 (k := 7) (m := 4) (by decide +kernel) hi,
      Bool.or_false, Bool.false_or]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb']; simp only [hi, decide_true, Bool.true_and]
    change v.getLsbD (8 * 5 + i) = b5.getLsbD i
    simp only [v, BitVec.getLsbD_or,
      getLsbD_byteShift_ne b0 (k := 0) (m := 5) (by decide +kernel) hi,
      getLsbD_byteShift_ne b1 (k := 1) (m := 5) (by decide +kernel) hi,
      getLsbD_byteShift_ne b2 (k := 2) (m := 5) (by decide +kernel) hi,
      getLsbD_byteShift_ne b3 (k := 3) (m := 5) (by decide +kernel) hi,
      getLsbD_byteShift_ne b4 (k := 4) (m := 5) (by decide +kernel) hi,
      getLsbD_byteShift_eq b5 (k := 5) (by decide +kernel) hi,
      getLsbD_byteShift_ne b6 (k := 6) (m := 5) (by decide +kernel) hi,
      getLsbD_byteShift_ne b7 (k := 7) (m := 5) (by decide +kernel) hi,
      Bool.or_false, Bool.false_or]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb']; simp only [hi, decide_true, Bool.true_and]
    change v.getLsbD (8 * 6 + i) = b6.getLsbD i
    simp only [v, BitVec.getLsbD_or,
      getLsbD_byteShift_ne b0 (k := 0) (m := 6) (by decide +kernel) hi,
      getLsbD_byteShift_ne b1 (k := 1) (m := 6) (by decide +kernel) hi,
      getLsbD_byteShift_ne b2 (k := 2) (m := 6) (by decide +kernel) hi,
      getLsbD_byteShift_ne b3 (k := 3) (m := 6) (by decide +kernel) hi,
      getLsbD_byteShift_ne b4 (k := 4) (m := 6) (by decide +kernel) hi,
      getLsbD_byteShift_ne b5 (k := 5) (m := 6) (by decide +kernel) hi,
      getLsbD_byteShift_eq b6 (k := 6) (by decide +kernel) hi,
      getLsbD_byteShift_ne b7 (k := 7) (m := 6) (by decide +kernel) hi,
      Bool.or_false, Bool.false_or]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb']; simp only [hi, decide_true, Bool.true_and]
    change v.getLsbD (8 * 7 + i) = b7.getLsbD i
    simp only [v, BitVec.getLsbD_or,
      getLsbD_byteShift_ne b0 (k := 0) (m := 7) (by decide +kernel) hi,
      getLsbD_byteShift_ne b1 (k := 1) (m := 7) (by decide +kernel) hi,
      getLsbD_byteShift_ne b2 (k := 2) (m := 7) (by decide +kernel) hi,
      getLsbD_byteShift_ne b3 (k := 3) (m := 7) (by decide +kernel) hi,
      getLsbD_byteShift_ne b4 (k := 4) (m := 7) (by decide +kernel) hi,
      getLsbD_byteShift_ne b5 (k := 5) (m := 7) (by decide +kernel) hi,
      getLsbD_byteShift_ne b6 (k := 6) (m := 7) (by decide +kernel) hi,
      getLsbD_byteShift_eq b7 (k := 7) (by decide +kernel) hi,
      Bool.false_or]

theorem allocMeta_ret_27b {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {fastOnly : Bool} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {physAvail slotsAvail physRem slotsRem cap : Nat} {st st' : Pure.MallocngState}
    {rb0 rb : X86Regs} {retAddr m : BitVec 64}
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hcap40 : 40 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (hwf : AllocMetaRegsWf rb0 rb)
    (hr12 : rb.readReg64 .r12 = m)
    (hpostPure : Pure.AllocMetaPostPure st st' m)
    (hmVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hPhysCap : 4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
        physRem ≤ maxHeapPhysInit vg)
    (hStepOutcome : AllocMetaStepOutcome fastOnly st st' physAvail slotsAvail physRem slotsRem)
    (hAvCnt : st.availMetaCount - 1 ≤ st'.availMetaCount) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    let base := pl.atomAddr malloc_alloc_metaAtomId
    let rsp0 := rb0.readReg64 .rsp
    X86.Reaches cfg (base + 0x27b#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
       AllocMetaSavedFrame rsp0 retAddr cap (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
       X86.ptsToU64 m .full 0#64 ∗ X86.ptsToU64 (m + 8#64) .full 0#64 ∗ X86.ptsToUninit (m + 16#64) 24 ∗
       UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' ∗
       AllocatorExtraInv physRem st')
      (AllocMetaCoreReturnPost vg fastOnly pl physAvail slotsAvail st rb0 retAddr cap) := by
  intro cfg base rsp0
  unfold AllocMetaSavedFrame
  -- `0x27b`: `add $0x10, %rsp` (4B: `48 83 c4 10`)
  have hc27b := allocMeta_noReloc (off := 0x27b) (len := 4) (bs := [0x48#8, 0x83#8, 0xc4#8, 0x10#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hs27b := step_addsub_r64_imm (cfg := cfg) (pc := base + 0x27b#64) (imm := 16#64)
    (bs := [0x48#8, 0x83#8, 0xc4#8, 0x10#8])
    (op := .add) (r := .rsp) (rb := rb) (Or.inl rfl) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc27b hs27b (by sep_perm) ?_
  have hpc27f : base + 0x27b#64 + BitVec.ofNat 64 [0x48#8, 0x83#8, 0xc4#8, 0x10#8].length = base + 0x27f#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [hpc27f]
  have hAddIf : (if AluOp.add = AluOp.add then rb.readReg64 .rsp + 16#64 else rb.readReg64 .rsp - 16#64) =
      rsp0 - 24#64 := by
    simp only [↓reduceIte]; dsimp only [rsp0]; rw [hwf.1, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl
  rw [hAddIf]
  have hdf27f : (match AluOp.add with
      | .add => computeAdd .Q64 (rb.readReg64 .rsp) 16#64 false rb.rflags.df
      | _ => computeSub .Q64 (rb.readReg64 .rsp) 16#64 false rb.rflags.df).2.df = false :=
    hwf.2.2.2.2.1
  generalize (match AluOp.add with
      | .add => computeAdd .Q64 (rb.readReg64 .rsp) 16#64 false rb.rflags.df
      | _ => computeSub .Q64 (rb.readReg64 .rsp) 16#64 false rb.rflags.df).2 = rf27f at hdf27f ⊢
  -- `0x27f`: `mov %r12, %rax` (3B: `4c 89 e0`)
  have hc27f := allocMeta_noReloc (off := 0x27f) (len := 3) (bs := [0x4c#8, 0x89#8, 0xe0#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let rb27f := (rb.writeReg64 .rsp (rsp0 - 24#64)).setRFlags rf27f
  have hs27f := step_mov_r64_r64 (cfg := cfg) (pc := base + 0x27f#64) (bs := [0x4c#8, 0x89#8, 0xe0#8])
    (dst := .rax) (src := .r12) (rb := rb27f) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc27f hs27f (by sep_perm) ?_
  have hpc282 : base + 0x27f#64 + BitVec.ofNat 64 [0x4c#8, 0x89#8, 0xe0#8].length = base + 0x282#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [hpc282]
  -- `0x282`: `pop %rbx` (1B: `5b`)
  let rb282 := rb27f.writeReg64 .rax (rb27f.readReg64 .r12)
  have hc282 := allocMeta_noReloc (off := 0x282) (len := 1) (bs := [0x5b#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hs282 := X86.step_pop_reg64 (cfg := cfg) (pc := base + 0x282#64) (bs := [0x5b#8])
    (dst := .rbx) (rb := rb282) (q := .full) (v := rb0.readReg64 .rbx) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hrsp282 : rb282.readReg64 .rsp = rsp0 - 24#64 := by
    dsimp only [rb282, rb27f]
    rw [readReg64_writeReg64_of_ne _ (by decide +kernel), readReg64_setRFlags, readReg64_writeReg64_self]
  refine step_bind hc282 (by rw [hrsp282] at hs282; exact hs282) (by sep_perm) ?_
  have hpc283 : base + 0x282#64 + BitVec.ofNat 64 [0x5b#8].length = base + 0x283#64 := by rw [BitVec.add_assoc]; rfl
  rw [hpc283]
  -- `0x283`: `pop %rbp` (1B: `5d`)
  let rb283 := (rb282.writeReg64 .rsp (rsp0 - 24#64 + 8#64)).writeReg64 .rbx (rb0.readReg64 .rbx)
  have hc283 := allocMeta_noReloc (off := 0x283) (len := 1) (bs := [0x5d#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hs283 := X86.step_pop_reg64 (cfg := cfg) (pc := base + 0x283#64) (bs := [0x5d#8])
    (dst := .rbp) (rb := rb283) (q := .full) (v := rb0.readReg64 .rbp) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hrsp283 : rb283.readReg64 .rsp = rsp0 - 16#64 := by
    dsimp only [rb283]; rw [readReg64_writeReg64_of_ne _ (by decide +kernel), readReg64_writeReg64_self,
      BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl
  refine step_bind hc283 (by rw [hrsp283] at hs283; exact hs283) (by sep_perm) ?_
  have hpc284 : base + 0x283#64 + BitVec.ofNat 64 [0x5d#8].length = base + 0x284#64 := by rw [BitVec.add_assoc]; rfl
  rw [hpc284]
  -- `0x284`: `pop %r12` (2B: `41 5c`)
  let rb284 := (rb283.writeReg64 .rsp (rsp0 - 16#64 + 8#64)).writeReg64 .rbp (rb0.readReg64 .rbp)
  have hc284 := allocMeta_noReloc (off := 0x284) (len := 2) (bs := [0x41#8, 0x5c#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hs284 := X86.step_pop_reg64 (cfg := cfg) (pc := base + 0x284#64) (bs := [0x41#8, 0x5c#8])
    (dst := .r12) (rb := rb284) (q := .full) (v := rb0.readReg64 .r12) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hrsp284 : rb284.readReg64 .rsp = rsp0 - 8#64 := by
    dsimp only [rb284]; rw [readReg64_writeReg64_of_ne _ (by decide +kernel), readReg64_writeReg64_self,
      BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl
  refine step_bind hc284 (by rw [hrsp284] at hs284; exact hs284) (by sep_perm) ?_
  have hpc286 : base + 0x284#64 + BitVec.ofNat 64 [0x41#8, 0x5c#8].length = base + 0x286#64 := by rw [BitVec.add_assoc]; rfl
  rw [hpc286]
  -- Reclaim the 40-byte stack frame back into `stackBytes rsp0 cap` before `ret`
  refine X86.Reaches.bupd_left
    (by
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsToUninit (rsp0 - 40#64) 16 ∗
              X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rbx) ∗
              X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .rbp) ∗
              X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .r12) ∗
              X86.stackBytes (rsp0 - 40#64) (cap - 40)) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ (allocMeta_reclaim_frame hcap40 hcap264)) ?_
      exact X86.bupd_frame_r _ _) ?_
  -- Materialize `m + 32` (`flags`) from `ptsToUninit (m + 16) 24` so callers performing atomic
  -- RMW (`and qword ptr [m + 32], 0xfff`) have initialized 8-byte ownership.
  have hSplit24 : X86.ptsToUninit (m + 16#64) 24 =
      (X86.ptsToUninit (m + 16#64) 16 ∗ X86.ptsToUninit (m + 32#64) 8) := by
    have h := X86.ptsToUninit_add (addr := m + 16#64) (n := 16) (m := 8) (by decide +kernel)
    have ha : (m + 16#64) + BitVec.ofNat 64 16 = m + 32#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha] at h; exact h
  refine X86.Reaches.mono_pre (by rw [hSplit24]; sep_perm :
    _ ⊢ (X86.ptsToUninit (m + 32#64) 8 ∗ _)) ?_
  refine X86.Reaches.ptsToUninit_to_ptsTo (m + 32#64) 8 fun bsFlags hBsLen => ?_
  obtain ⟨oldFlags, hEncFlags⟩ := leBytes64_of_list8 bsFlags hBsLen
  -- `0x286`: `ret` (1B: `c3`)
  let rb286 := (rb284.writeReg64 .rsp (rsp0 - 8#64 + 8#64)).writeReg64 .r12 (rb0.readReg64 .r12)
  have hc286 := allocMeta_noReloc (off := 0x286) (len := 1) (bs := [0xc3#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hs286 := X86.step_ret (cfg := cfg) (pc := base + 0x286#64) (rb := rb286) (retAddr := retAddr) (q := .full) rfl
  have hrsp286 : rb286.readReg64 .rsp = rsp0 := by
    dsimp only [rb286]; rw [readReg64_writeReg64_of_ne _ (by decide +kernel), readReg64_writeReg64_self, BitVec.sub_add_cancel]
  refine X86.Reaches.conseq
    (by
      refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hc286) ?_
      unfold X86.retSlot
      have hretSlot : X86.ptsToU64 rsp0 .full retAddr =
          X86.ptsToU64 (rb286.readReg64 .rsp) .full retAddr := by rw [hrsp286]
      rw [hretSlot]
      sep_perm)
    (fun pc' => ?_)
    (X86.Reaches.frame
      (X86.stackBytes rsp0 cap ∗
       X86.ptsToU64 m .full 0#64 ∗ X86.ptsToU64 (m + 8#64) .full 0#64 ∗
       X86.ptsToUninit (m + 16#64) 16 ∗ X86.ptsTo (m + 32#64) .full bsFlags ∗
       UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' ∗
       AllocatorExtraInv physRem st')
      hs286)
  unfold AllocMetaCoreReturnPost
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (⌜pc' = retAddr⌝ ∗ _)) (X86.sepConj_mono_right _ ?_)
  let rbFinal := rb286.writeReg64 .rsp (rb286.readReg64 .rsp + 8#64)
  have hPres : SysvPreserved sysv6Cc rb0 rbFinal := by
    dsimp only [SysvPreserved]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [rbFinal]; rw [readReg64_writeReg64_self, hrsp286]
    · change rf27f.df = rb0.rflags.df; rw [hdf27f, hwf.2.2.2.2.2]
    · intro loc hmem
      dsimp only [sysv6Cc, mkX86Cc, x86PreservedLocs] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only [x86LocEnv, rbFinal, rb286, rb284, rb283]
        rw [readReg64_writeReg64_of_ne _ (by decide +kernel), readReg64_writeReg64_of_ne _ (by decide +kernel),
            readReg64_writeReg64_of_ne _ (by decide +kernel), readReg64_writeReg64_of_ne _ (by decide +kernel),
            readReg64_writeReg64_of_ne _ (by decide +kernel), readReg64_writeReg64_self]
      · dsimp only [x86LocEnv, rbFinal, rb286, rb284]
        rw [readReg64_writeReg64_of_ne _ (by decide +kernel), readReg64_writeReg64_of_ne _ (by decide +kernel),
            readReg64_writeReg64_of_ne _ (by decide +kernel), readReg64_writeReg64_self]
      · dsimp only [x86LocEnv, rbFinal, rb286]
        rw [readReg64_writeReg64_of_ne _ (by decide +kernel), readReg64_writeReg64_self]
      · dsimp only [x86LocEnv, rbFinal, rb286, rb284, rb283, rb282, rb27f]
        rw [readReg64_writeReg64_of_ne _ (by decide +kernel), readReg64_writeReg64_of_ne _ (by decide +kernel),
            readReg64_writeReg64_of_ne _ (by decide +kernel), readReg64_writeReg64_of_ne _ (by decide +kernel),
            readReg64_writeReg64_of_ne _ (by decide +kernel), readReg64_writeReg64_of_ne _ (by decide +kernel),
            readReg64_writeReg64_of_ne _ (by decide +kernel), readReg64_writeReg64_of_ne _ (by decide +kernel),
            readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide +kernel)]; exact congrArg (Val.int .w64) hwf.2.1
      · dsimp only [x86LocEnv, rbFinal, rb286, rb284, rb283, rb282, rb27f]
        rw [readReg64_writeReg64_of_ne _ (by decide +kernel), readReg64_writeReg64_of_ne _ (by decide +kernel),
            readReg64_writeReg64_of_ne _ (by decide +kernel), readReg64_writeReg64_of_ne _ (by decide +kernel),
            readReg64_writeReg64_of_ne _ (by decide +kernel), readReg64_writeReg64_of_ne _ (by decide +kernel),
            readReg64_writeReg64_of_ne _ (by decide +kernel), readReg64_writeReg64_of_ne _ (by decide +kernel),
            readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide +kernel)]; exact congrArg (Val.int .w64) hwf.2.2.1
      · dsimp only [x86LocEnv, rbFinal, rb286, rb284, rb283, rb282, rb27f]
        rw [readReg64_writeReg64_of_ne _ (by decide +kernel), readReg64_writeReg64_of_ne _ (by decide +kernel),
            readReg64_writeReg64_of_ne _ (by decide +kernel), readReg64_writeReg64_of_ne _ (by decide +kernel),
            readReg64_writeReg64_of_ne _ (by decide +kernel), readReg64_writeReg64_of_ne _ (by decide +kernel),
            readReg64_writeReg64_of_ne _ (by decide +kernel), readReg64_writeReg64_of_ne _ (by decide +kernel),
            readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide +kernel)]; exact congrArg (Val.int .w64) hwf.2.2.2.1
  have hRax : rbFinal.readReg64 .rax = m := by
    dsimp only [rbFinal, rb286, rb284, rb283, rb282, rb27f]
    rw [readReg64_writeReg64_of_ne _ (by decide +kernel), readReg64_writeReg64_of_ne _ (by decide +kernel),
        readReg64_writeReg64_of_ne _ (by decide +kernel), readReg64_writeReg64_of_ne _ (by decide +kernel),
        readReg64_writeReg64_of_ne _ (by decide +kernel), readReg64_writeReg64_of_ne _ (by decide +kernel),
        readReg64_writeReg64_of_ne _ (by decide +kernel), readReg64_writeReg64_self,
        readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide +kernel), hr12]
  have hRets : readCallConvRets sysv6Cc rbFinal = [.int .w64 m] := by
    dsimp only [readCallConvRets, sysv6Cc, mkX86Cc, List.map, x86LocEnv]; rw [hRax]
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbFinal)
  refine X86.pure_sepConj_intro_left hPres ?_
  rw [hRets]
  refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepExists_intro _ st'))))
  refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepExists_intro _ physRem))))
  refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepExists_intro _ slotsRem))))
  refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _
      (X86.pure_sepConj_intro_left ⟨hpostPure, hmVa, hPhysCap, hStepOutcome, hAvCnt⟩ X86.Entails.rfl))))
  have hret : X86.ptsToU64 (rb286.readReg64 .rsp) .full retAddr =
      X86.retSlot (rb0.readReg64 .rsp) retAddr := by rw [hrsp286]; rfl
  have hFlagsEx : X86.ptsTo (m + 32#64) .full bsFlags ⊢
      ∃ₛ v : BitVec 64, X86.ptsToU64 (m + 32#64) .full v := by
    rw [← hEncFlags]
    exact X86.sepExists_intro (fun v : BitVec 64 => X86.ptsToU64 (m + 32#64) .full v) oldFlags
  rw [hret]
  dsimp only [rsp0]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (m + 32#64) .full bsFlags ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hFlagsEx) ?_
  sep_perm

/-- Zero `m->next` (`0x26a`) and `m->prev` (`0x273`) over uninitialized `ptsToUninit m 40`, then return. -/
theorem allocMeta_epilogue_uninit_26a {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {fastOnly : Bool} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {physAvail slotsAvail physRem slotsRem cap : Nat} {st st' : Pure.MallocngState}
    {rb0 rb : X86Regs} {retAddr m : BitVec 64}
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hcap40 : 40 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (hwf : AllocMetaRegsWf rb0 rb) (hr12 : rb.readReg64 .r12 = m)
    (hpostPure : Pure.AllocMetaPostPure st st' m)
    (hmVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hPhysCap : 4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
        physRem ≤ maxHeapPhysInit vg)
    (hStepOutcome : AllocMetaStepOutcome fastOnly st st' physAvail slotsAvail physRem slotsRem)
    (hAvCnt : st.availMetaCount - 1 ≤ st'.availMetaCount) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    let base := pl.atomAddr malloc_alloc_metaAtomId
    X86.Reaches cfg (base + 0x26a#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
       AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
         (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
       X86.ptsToUninit m 40 ∗
       UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' ∗
       AllocatorExtraInv physRem st')
      (AllocMetaCoreReturnPost vg fastOnly pl physAvail slotsAvail st rb0 retAddr cap) := by
  intro cfg base
  have hmSplit : X86.ptsToUninit m 40 =
      (X86.ptsToUninit m 8 ∗ X86.ptsToUninit (m + 8#64) 8 ∗ X86.ptsToUninit (m + 16#64) 24) := by
    have h1 := X86.ptsToUninit_add (addr := m) (n := 8) (m := 32) (by decide +kernel)
    have h2 := X86.ptsToUninit_add (addr := m + 8#64) (n := 8) (m := 24) (by decide +kernel)
    have ha : m + 8#64 + 8#64 = m + 16#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha] at h2; rw [show (40 : Nat) = 8 + 32 from rfl, h1, show (32 : Nat) = 8 + 24 from rfl, h2]
  rw [hmSplit]
  -- `0x26a`: `movq $0, 8(%r12)` (9B)
  have hc26a := allocMeta_noReloc (off := 0x26a) (len := 9)
    (bs := [0x49#8, 0xc7#8, 0x44#8, 0x24#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hs26a := step_mov_store64_uninit (cfg := cfg) (pc := base + 0x26a#64) (addr := m + 8#64)
    (bs := [0x49#8, 0xc7#8, 0x44#8, 0x24#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    (ma := { seg := .none, base := some .r12, index := none, disp := 8#64, ripRel := false, addr32 := false })
    (src := .imm 0#64) (rb := rb) (newVal := 0#64) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simp [evalAddrRegs, hr12]) rfl (Or.inr ⟨0#64, rfl⟩)
  refine step_bind hc26a hs26a (by sep_perm) ?_
  have hpc273 : base + 0x26a#64 + BitVec.ofNat 64 9 = base + 0x273#64 := by rw [BitVec.add_assoc]; rfl
  rw [show ([0x49#8, 0xc7#8, 0x44#8, 0x24#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] : List (BitVec 8)).length = 9 from rfl,
      hpc273]
  -- `0x273`: `movq $0, (%r12)` (8B)
  have hc273 := allocMeta_noReloc (off := 0x273) (len := 8)
    (bs := [0x49#8, 0xc7#8, 0x04#8, 0x24#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hs273 := step_mov_store64_uninit (cfg := cfg) (pc := base + 0x273#64) (addr := m)
    (bs := [0x49#8, 0xc7#8, 0x04#8, 0x24#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    (ma := { seg := .none, base := some .r12, index := none, disp := 0#64, ripRel := false, addr32 := false })
    (src := .imm 0#64) (rb := rb) (newVal := 0#64) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simp [evalAddrRegs, hr12]) rfl (Or.inr ⟨0#64, rfl⟩)
  refine step_bind hc273 hs273 (by sep_perm) ?_
  have hpc27b : base + 0x273#64 + BitVec.ofNat 64 8 = base + 0x27b#64 := by rw [BitVec.add_assoc]; rfl
  rw [show ([0x49#8, 0xc7#8, 0x04#8, 0x24#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] : List (BitVec 8)).length = 8 from rfl,
      hpc27b]
  exact X86.Reaches.mono_pre (by sep_perm)
    (allocMeta_ret_27b hreal hcap40 hcap264 hwf hr12 hpostPure hmVa hPhysCap hStepOutcome hAvCnt)

/-- Zero `m->next` (`0x26a`) and `m->prev` (`0x273`) over initialized `ptsToU64` (`free_meta_head` pop),
    then return. -/
theorem allocMeta_epilogue_full_26a {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {fastOnly : Bool} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {physAvail slotsAvail physRem slotsRem cap : Nat} {st st' : Pure.MallocngState}
    {rb0 rb : X86Regs} {retAddr m oldPrev oldNext : BitVec 64}
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hcap40 : 40 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (hwf : AllocMetaRegsWf rb0 rb) (hr12 : rb.readReg64 .r12 = m)
    (hpostPure : Pure.AllocMetaPostPure st st' m)
    (hmVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hPhysCap : 4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
        physRem ≤ maxHeapPhysInit vg)
    (hStepOutcome : AllocMetaStepOutcome fastOnly st st' physAvail slotsAvail physRem slotsRem)
    (hAvCnt : st.availMetaCount - 1 ≤ st'.availMetaCount) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    let base := pl.atomAddr malloc_alloc_metaAtomId
    X86.Reaches cfg (base + 0x26a#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
       AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
         (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
       X86.ptsToU64 m .full oldPrev ∗ X86.ptsToU64 (m + 8#64) .full oldNext ∗
       X86.ptsToUninit (m + 16#64) 24 ∗
       UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' ∗
       AllocatorExtraInv physRem st')
      (AllocMetaCoreReturnPost vg fastOnly pl physAvail slotsAvail st rb0 retAddr cap) := by
  intro cfg base
  -- `0x26a`: `movq $0, 8(%r12)` (9B)
  have hc26a := allocMeta_noReloc (off := 0x26a) (len := 9)
    (bs := [0x49#8, 0xc7#8, 0x44#8, 0x24#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hs26a := step_mov_store64_full (cfg := cfg) (pc := base + 0x26a#64) (addr := m + 8#64)
    (bs := [0x49#8, 0xc7#8, 0x44#8, 0x24#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    (ma := { seg := .none, base := some .r12, index := none, disp := 8#64, ripRel := false, addr32 := false })
    (src := .imm 0#64) (rb := rb) (oldVal := oldNext) (newVal := 0#64) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simp [evalAddrRegs, hr12]) rfl (Or.inr ⟨0#64, rfl⟩)
  refine step_bind hc26a hs26a (by sep_perm) ?_
  have hpc273 : base + 0x26a#64 + BitVec.ofNat 64 9 = base + 0x273#64 := by rw [BitVec.add_assoc]; rfl
  rw [show ([0x49#8, 0xc7#8, 0x44#8, 0x24#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] : List (BitVec 8)).length = 9 from rfl,
      hpc273]
  -- `0x273`: `movq $0, (%r12)` (8B)
  have hc273 := allocMeta_noReloc (off := 0x273) (len := 8)
    (bs := [0x49#8, 0xc7#8, 0x04#8, 0x24#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hs273 := step_mov_store64_full (cfg := cfg) (pc := base + 0x273#64) (addr := m)
    (bs := [0x49#8, 0xc7#8, 0x04#8, 0x24#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    (ma := { seg := .none, base := some .r12, index := none, disp := 0#64, ripRel := false, addr32 := false })
    (src := .imm 0#64) (rb := rb) (oldVal := oldPrev) (newVal := 0#64) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simp [evalAddrRegs, hr12]) rfl (Or.inr ⟨0#64, rfl⟩)
  refine step_bind hc273 hs273 (by sep_perm) ?_
  have hpc27b : base + 0x273#64 + BitVec.ofNat 64 8 = base + 0x27b#64 := by rw [BitVec.add_assoc]; rfl
  rw [show ([0x49#8, 0xc7#8, 0x04#8, 0x24#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] : List (BitVec 8)).length = 8 from rfl,
      hpc27b]
  exact X86.Reaches.mono_pre (by sep_perm)
    (allocMeta_ret_27b hreal hcap40 hcap264 hwf hr12 hpostPure hmVa hPhysCap hStepOutcome hAvCnt)

/-- Shared `0x257..0x26a` tail: stores `ctx.avail_meta_count := rax`, `ctx.avail_meta := r12 + 40`,
    then enters `allocMeta_epilogue_uninit_26a`. -/
theorem allocMeta_tail_257 {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {fastOnly : Bool} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {physAvail slotsAvail physRem slotsRem cap : Nat} {st st' : Pure.MallocngState}
    {rb0 rb : X86Regs} {retAddr m oldAv oldCnt : BitVec 64} {R : X86.SepProp}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hcap40 : 40 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (hwf : AllocMetaRegsWf rb0 rb) (hr12 : rb.readReg64 .r12 = m)
    (hrax : rb.readReg64 .rax = BitVec.ofNat 64 st'.availMetaCount)
    (hav' : st'.availMeta = m + 40#64)
    (hpostPure : Pure.AllocMetaPostPure st st' m)
    (hmVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hPhysCap : 4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
        physRem ≤ maxHeapPhysInit vg)
    (hStepOutcome : AllocMetaStepOutcome fastOnly st st' physAvail slotsAvail physRem slotsRem)
    (hAvCnt : st.availMetaCount - 1 ≤ st'.availMetaCount)
    (hReasm : (X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT)
          .full (BitVec.ofNat 64 st'.availMetaCount) ∗
        X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META)
          .full st'.availMeta ∗ R) ⊢
      (UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' ∗
       AllocatorExtraInv physRem st')) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    let base := pl.atomAddr malloc_alloc_metaAtomId
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    X86.Reaches cfg (base + 0x257#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
       AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
         (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
       X86.ptsToUninit m 40 ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full oldCnt ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full oldAv ∗ R)
      (AllocMetaCoreReturnPost vg fastOnly pl physAvail slotsAvail st rb0 retAddr cap) := by
  intro cfg base ctxAddr
  -- `0x257`: `mov %rax, AVAIL_META_COUNT(%rip)` (7B: `48 89 05 [b0..b3]`, reloc at `0x25a`, addend `0x1c`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x257) (relocOff := 0x25a) (len := 7) (addend := 0x1c)
    (pfx := [0x48#8, 0x89#8, 0x05#8]) (sfx := [])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) with
    ⟨b0, b1, b2, b3, hc257, ha257⟩
  have hdec257 : X86.decode [0x48#8, 0x89#8, 0x05#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.mem (ripRelAddr b0 b1 b2 b3)) (.reg .rax), 7) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  have hs257 := step_mov_store64_full (cfg := cfg) (pc := base + 0x257#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT)
    (bs := [0x48#8, 0x89#8, 0x05#8, b0, b1, b2, b3]) (rb := rb)
    (oldVal := oldCnt) (newVal := BitVec.ofNat 64 st'.availMetaCount)
    rfl (by simp) (by simp) hdec257
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x257#64 + 7#64 = base + BitVec.ofNat 64 (0x257 + 7) := by rw [BitVec.add_assoc]; rfl
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha257]
      rfl)
    hrax (Or.inl ⟨.rax, rfl⟩)
  refine step_bind (by simpa using hc257) hs257 (by sep_perm) ?_
  have hpc25e : base + 0x257#64 + BitVec.ofNat 64 ([0x48#8, 0x89#8, 0x05#8, b0, b1, b2, b3] : List (BitVec 8)).length =
      base + 0x25e#64 := by rw [BitVec.add_assoc]; rfl
  rw [hpc25e]
  -- `0x25e`: `lea 0x28(%r12), %rax` (5B: `49 8d 44 24 28`)
  have hc25e := allocMeta_noReloc (off := 0x25e) (len := 5) (bs := [0x49#8, 0x8d#8, 0x44#8, 0x24#8, 0x28#8])
    hreal (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hs25e := step_lea_r64 (cfg := cfg) (pc := base + 0x25e#64)
    (bs := [0x49#8, 0x8d#8, 0x44#8, 0x24#8, 0x28#8]) (dst := .rax)
    (ma := { seg := .none, base := some .r12, index := none, disp := 0x28#64, ripRel := false, addr32 := false })
    (rb := rb) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine step_bind hc25e hs25e (by sep_perm) ?_
  have hpc263 : base + 0x25e#64 + BitVec.ofNat 64 [0x49#8, 0x8d#8, 0x44#8, 0x24#8, 0x28#8].length =
      base + 0x263#64 := by rw [BitVec.add_assoc]; rfl
  rw [hpc263]
  -- `0x263`: `mov %rax, AVAIL_META(%rip)` (7B: `48 89 05 [c0..c3]`, reloc at `0x266`, addend `0x14`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x263) (relocOff := 0x266) (len := 7) (addend := 0x14)
    (pfx := [0x48#8, 0x89#8, 0x05#8]) (sfx := [])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) with
    ⟨c0, c1, c2, c3, hc263, ha263⟩
  have hdec263 : X86.decode [0x48#8, 0x89#8, 0x05#8, c0, c1, c2, c3] =
      some (.mov .Q64 (.mem (ripRelAddr c0 c1 c2 c3)) (.reg .rax), 7) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  let rb2 := rb.writeReg64 .rax (evalAddrRegs (base + 0x25e#64) 5 rb
    { seg := .none, base := some .r12, index := none, disp := 0x28#64, ripRel := false, addr32 := false })
  have hrax2 : rb2.readReg64 .rax = st'.availMeta := by
    dsimp only [rb2]; rw [readReg64_writeReg64_self]
    simp only [evalAddrRegs, Bool.false_eq_true, ↓reduceIte, hr12, BitVec.add_zero]
    rw [hav']
  have hs263 := step_mov_store64_full (cfg := cfg) (pc := base + 0x263#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META)
    (bs := [0x48#8, 0x89#8, 0x05#8, c0, c1, c2, c3]) (rb := rb2)
    (oldVal := oldAv) (newVal := st'.availMeta)
    rfl (by simp) (by simp) hdec263
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x263#64 + 7#64 = base + BitVec.ofNat 64 (0x263 + 7) := by rw [BitVec.add_assoc]; rfl
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha263]
      rfl)
    hrax2 (Or.inl ⟨.rax, rfl⟩)
  refine step_bind (by simpa using hc263) hs263 (by sep_perm) ?_
  have hpc26a : base + 0x263#64 + BitVec.ofNat 64 ([0x48#8, 0x89#8, 0x05#8, c0, c1, c2, c3] : List (BitVec 8)).length =
      base + 0x26a#64 := by rw [BitVec.add_assoc]; rfl
  rw [hpc26a]
  have hwf2 : AllocMetaRegsWf rb0 rb2 := by
    rcases hwf with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨by dsimp only [rb2]; rw [readReg64_writeReg64_of_ne _ (by decide +kernel)]; exact h1,
      by dsimp only [rb2]; rw [readReg64_writeReg64_of_ne _ (by decide +kernel)]; exact h2,
      by dsimp only [rb2]; rw [readReg64_writeReg64_of_ne _ (by decide +kernel)]; exact h3,
      by dsimp only [rb2]; rw [readReg64_writeReg64_of_ne _ (by decide +kernel)]; exact h4, h5, h6⟩
  have hr12_2 : rb2.readReg64 .r12 = m := by
    dsimp only [rb2]; rw [readReg64_writeReg64_of_ne _ (by decide +kernel)]; exact hr12
  refine X86.Reaches.mono_pre ?_
    (allocMeta_epilogue_uninit_26a hreal hcap40 hcap264 hwf2 hr12_2 hpostPure hmVa hPhysCap hStepOutcome hAvCnt)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT)
            .full (BitVec.ofNat 64 st'.availMetaCount) ∗
          X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st'.availMeta ∗ R) ∗ _)) ?_
  exact X86.Entails.trans (X86.sepConj_mono_left _ hReasm) (by sep_perm)

/-! ## 4. Slow-Path `meta_area` Freshness, Linking, & First-Slot Carve (`0x29f..0x2f8 -> 0x257`) -/

/-- Any freshly allocated 4096-byte page `ptsToUninit p 4096` is disjoint from every existing
    `MetaAreaDesc.base` in `areas`. -/
theorem ptsToUninit_fresh_metaAreas {vg : VaGranularity} {secret p : BitVec 64}
    (areas : List Pure.MetaAreaDesc) :
    (X86.ptsToUninit p 4096 ∗ sepList (MetaAreaAt x86VmResources vg secret) areas) ⊢
      (⌜∀ ma ∈ areas, p ≠ ma.base⌝ ∗
       X86.ptsToUninit p 4096 ∗ sepList (MetaAreaAt x86VmResources vg secret) areas) := by
  induction areas with
  | nil =>
    refine X86.pure_sepConj_intro_left (by simp) X86.Entails.rfl
  | cons hd tl ih =>
    rw [sepList_cons]
    by_cases hEq : p = hd.base
    · have hFalse : (X86.ptsToUninit p 4096 ∗ MetaAreaAt x86VmResources vg secret hd) ⊢ ⌜False⌝ := by
        unfold MetaAreaAt X86.ptsToU64
        rw [hEq]
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsToUninit hd.base 4096 ∗ X86.ptsTo hd.base .full (AsmCore.leBytes64 secret)) ∗ _)) ?_
        refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
        refine X86.Entails.trans X86.ptsToUninit_disjoint_ptsTo (X86.pure_elim fun hdisj =>
          X86.pure_intro (by simp only [AsmCore.leBytes64, List.length_cons, List.length_nil] at hdisj; omega))
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsToUninit p 4096 ∗ MetaAreaAt x86VmResources vg secret hd) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hFalse) ?_
      exact X86.pure_sepConj_elim_left False.elim
    · refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsToUninit p 4096 ∗ sepList (MetaAreaAt x86VmResources vg secret) tl) ∗
             MetaAreaAt x86VmResources vg secret hd)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ ih) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜∀ ma ∈ tl, p ≠ ma.base⌝ ∗ _)) ?_
      refine X86.pure_sepConj_elim_left fun htl => ?_
      refine X86.pure_sepConj_intro_left ?_ (by sep_perm)
      intro ma hma
      rcases List.mem_cons.mp hma with rfl | hmem
      · exact hEq
      · exact htl ma hmem

/-- Split a fresh 4096-byte page `ptsToUninit p 4096` into the header fields (`+0` check, `+8` next,
    `+16` nslots, `+20` pad), first carved `struct meta` slot (`[+24 .. +64)`), remaining 100
    uncarved slots (`[+64 .. +4064)`), and 32-byte trailing pad (`[+4064 .. +4096)`). -/
theorem ptsToUninit_4096_split_metaArea (p : BitVec 64) :
    X86.ptsToUninit p 4096 =
      (X86.ptsToUninit p 8 ∗
       X86.ptsToUninit (p + 8#64) 8 ∗
       X86.ptsToUninit (p + 16#64) 4 ∗
       X86.ptsToUninit (p + 20#64) 4 ∗
       X86.ptsToUninit (p + 24#64) 40 ∗
       X86.ptsToUninit (p + 64#64) 4000 ∗
       X86.ptsToUninit (p + 4064#64) 32) := by
  have h1 := X86.ptsToUninit_add (addr := p) (n := 8) (m := 4088) (by decide +kernel)
  have h2 := X86.ptsToUninit_add (addr := p + 8#64) (n := 8) (m := 4080) (by decide +kernel)
  have h3 := X86.ptsToUninit_add (addr := p + 16#64) (n := 4) (m := 4076) (by decide +kernel)
  have h4 := X86.ptsToUninit_add (addr := p + 20#64) (n := 4) (m := 4072) (by decide +kernel)
  have h5 := X86.ptsToUninit_add (addr := p + 24#64) (n := 40) (m := 4032) (by decide +kernel)
  have h6 := X86.ptsToUninit_add (addr := p + 64#64) (n := 4000) (m := 32) (by decide +kernel)
  have ha2 : p + 8#64 + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : p + 16#64 + 4#64 = p + 20#64 := by rw [BitVec.add_assoc]; rfl
  have ha4 : p + 20#64 + 4#64 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
  have ha5 : p + 24#64 + 40#64 = p + 64#64 := by rw [BitVec.add_assoc]; rfl
  have ha6 : p + 64#64 + 4000#64 = p + 4064#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha2] at h2; rw [ha3] at h3; rw [ha4] at h4; rw [ha5] at h5; rw [ha6] at h6
  rw [show (4096 : Nat) = 8 + 4088 from rfl, h1, show (4088 : Nat) = 8 + 4080 from rfl, h2,
      show (4080 : Nat) = 4 + 4076 from rfl, h3, show (4076 : Nat) = 4 + 4072 from rfl, h4,
      show (4072 : Nat) = 40 + 4032 from rfl, h5, show (4032 : Nat) = 4000 + 32 from rfl, h6]



/-- Continuation type of `allocMeta_link_29f`. -/
abbrev AllocMetaLink29fType : Prop :=
  ∀ {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {physAvail slotsAvail physRem slotsRem cap : Nat}
    {st : Pure.MallocngState} {fromMmap : Bool}
    {newAvailAreas newShift : Nat} {newCtxBrk newBrkCur p oldAvailBrk retAddr : BitVec 64}
    {rb0 rb : X86Regs}
    (_hPl : MallocngX86Placement pl) (_hLh : AllocMetaLinkHyps pl)
    (_hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (_hcap40 : 40 ≤ cap) (_hcap264 : cap ≤ 2 ^ 64)
    (_hPhys4 : 4096 ≤ physAvail)
    (_hPhysRemEq : physRem = physAvail - 4096)
    (_hSlotsRemLo : slotsAvail - 2 ≤ slotsRem) (_hSlotsRemHi : slotsRem ≤ slotsAvail)
    (_hInv : Pure.MallocngStateInv st) (_hVa : X86VaBounds st)
    (_hCap0 : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
      X86_MAX_HEAP_PHYS_INIT)
    (_hBrkLim0 : st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat)
    (_hinit : st.initDone = 1) (_hring : st.freeMetaRing = []) (_havc0 : st.availMetaCount = 0)
    (_hp_pg : p.toNat % 4096 = 0)
    (_hp_min : Pure.PURE_MMAP_MIN_ADDR ≤ p.toNat)
    (_hp_x86lim : p.toNat + 4096 + 4096 * newAvailAreas ≤ X86_USER_VA_LIMIT.toNat)
    (_hsh_le : newShift ≤ 35)
    (_hbrk_ge : st.brkStart.toNat ≤ newBrkCur.toNat)
    (_hbrk_le : newBrkCur.toNat ≤ st.brkStart.toNat + 8192 + 4096 * (st.metaAreas.length + 1))
    (_hbrk_x86 : newBrkCur.toNat ≤ X86_USER_VA_LIMIT.toNat)
    (_hctxBrk_zero : newCtxBrk ≠ 0#64)
    (_hctxBrk_eq : newCtxBrk ≠ -1#64 → newCtxBrk = newBrkCur ∧ newCtxBrk.toNat % 4096 = 0)
    (_hshift_lb : 0 < newShift →
      2 ^ (newShift + 1) - 2 - 2 * newShift ≤
        Pure.mprotectMetaCount st.metaAreas + (if fromMmap then 1 else 0) + newAvailAreas)
    (_hwf : AllocMetaRegsWf rb0 rb) (_hrbx : rb.readReg64 .rbx = p),
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    let base := pl.atomAddr malloc_alloc_metaAtomId
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    X86.Reaches cfg (base + 0x29f#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
       AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
         (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
       X86.ptsToUninit p 4096 ∗
       (if 0 < newAvailAreas then X86.protNoneRange (p + 4096#64) (4096 * newAvailAreas) else X86.emp) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
       X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
       X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full (BitVec.ofNat 64 (newAvailAreas + 1)) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 newShift) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st.metaAreaHead ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st.metaAreaTail ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full oldAvailBrk ∗
       u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
         ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
       u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
       X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
       X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
       X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
       X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full newCtxBrk ∗
       sepList MetaSlot st.groups ∗
       sepList (GroupAt x86VmResources vg) st.groups ∗
       sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
       FreeMetaRingSep st.freeMetaRing ∗
       X86.brkOwn st.brkStart newBrkCur ∗
       SlabPool x86VmResources vg physRem slotsRem)
      (AllocMetaCoreReturnPost vg false pl physAvail slotsAvail st rb0 retAddr cap)


/-- Continuation type of `allocMeta_mprotect_297`. -/
abbrev AllocMetaMprotect297Type : Prop :=
  ∀ {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {ctxCallee : X86.SepProp} [X86.SepPersistent ctxCallee]
    {physAvail slotsAvail physRem slotsRem cap : Nat}
    {st : Pure.MallocngState} {newAvailAreas newShift : Nat}
    {newCtxBrk newBrkCur p oldAvailBrk retAddr : BitVec 64} {rb0 rb : X86Regs}
    (_hPl : MallocngX86Placement pl) (_hLh : AllocMetaLinkHyps pl)
    (_hSpecs : AllocMetaCalleeSpecs ⟨X86.Program.pureMem, onExit, oom, onFault⟩ vg pl ctxCallee)
    (_hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (_hcap128 : 128 ≤ cap) (_hcap264 : cap ≤ 2 ^ 64)
    (_hspAlign0 : rspAlignedEntry (rb0.readReg64 .rsp))
    (_hPhys4 : 4096 ≤ physAvail)
    (_hPhysRemEq : physRem = physAvail - 4096)
    (_hSlotsRemLo : slotsAvail - 2 ≤ slotsRem) (_hSlotsRemHi : slotsRem ≤ slotsAvail)
    (_hInv : Pure.MallocngStateInv st) (_hVa : X86VaBounds st)
    (_hCap0 : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
      X86_MAX_HEAP_PHYS_INIT)
    (_hBrkLim0 : st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat)
    (_hinit : st.initDone = 1) (_hring : st.freeMetaRing = []) (_havc0 : st.availMetaCount = 0)
    (_hp_pg : p.toNat % 4096 = 0)
    (_hp_min : Pure.PURE_MMAP_MIN_ADDR ≤ p.toNat)
    (_hp_x86lim : p.toNat + 4096 + 4096 * newAvailAreas ≤ X86_USER_VA_LIMIT.toNat)
    (_hsh_le : newShift ≤ 35)
    (_hbrk_ge : st.brkStart.toNat ≤ newBrkCur.toNat)
    (_hbrk_le : newBrkCur.toNat ≤ st.brkStart.toNat + 8192 + 4096 * (st.metaAreas.length + 1))
    (_hbrk_x86 : newBrkCur.toNat ≤ X86_USER_VA_LIMIT.toNat)
    (_hctxBrk_zero : newCtxBrk ≠ 0#64)
    (_hctxBrk_eq : newCtxBrk ≠ -1#64 → newCtxBrk = newBrkCur ∧ newCtxBrk.toNat % 4096 = 0)
    (_hshift_lb : 0 < newShift →
      2 ^ (newShift + 1) - 2 - 2 * newShift ≤
        Pure.mprotectMetaCount st.metaAreas + 1 + newAvailAreas)
    (_hwf : AllocMetaRegsWf rb0 rb) (_hrbx : rb.readReg64 .rbx = p) (_hal : rb.readReg8 .al = 1#8),
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    let base := pl.atomAddr malloc_alloc_metaAtomId
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    X86.Reaches cfg (base + 0x297#64)
      (X86.codeAt base slice ∗ ctxCallee ∗ X86.regsOwn rb ∗
       AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
         (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
       X86.protNoneRange p 4096 ∗ X86.physMemOwn 4096 ∗
       (if 0 < newAvailAreas then X86.protNoneRange (p + 4096#64) (4096 * newAvailAreas) else X86.emp) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
       X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
       X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full (BitVec.ofNat 64 (newAvailAreas + 1)) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 newShift) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st.metaAreaHead ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st.metaAreaTail ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full oldAvailBrk ∗
       u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
         ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
       u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
       X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
       X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
       X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
       X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full newCtxBrk ∗
       sepList MetaSlot st.groups ∗
       sepList (GroupAt x86VmResources vg) st.groups ∗
       sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
       FreeMetaRingSep st.freeMetaRing ∗
       X86.brkOwn st.brkStart newBrkCur ∗
       SlabPool x86VmResources vg physRem slotsRem)
      (AllocMetaCoreReturnPost vg false pl physAvail slotsAvail st rb0 retAddr cap)


/-- Continuation type of `allocMeta_cached_287`. -/
abbrev AllocMetaCached287Type : Prop :=
  ∀ {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {ctxCallee : X86.SepProp} [X86.SepPersistent ctxCallee]
    {physAvail slotsAvail cap : Nat} {st : Pure.MallocngState}
    {rb0 rb : X86Regs} {retAddr : BitVec 64}
    (_hPl : MallocngX86Placement pl) (_hLh : AllocMetaLinkHyps pl)
    (_hSpecs : AllocMetaCalleeSpecs ⟨X86.Program.pureMem, onExit, oom, onFault⟩ vg pl ctxCallee)
    (_hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (_hcap128 : 128 ≤ cap) (_hcap264 : cap ≤ 2 ^ 64)
    (_hspAlign0 : rspAlignedEntry (rb0.readReg64 .rsp))
    (_hPhys4 : 4096 ≤ physAvail)
    (_hInv : Pure.MallocngStateInv st) (_hVa : X86VaBounds st)
    (_hCap0 : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
      X86_MAX_HEAP_PHYS_INIT)
    (_hAvLim0 : 0 < st.availMetaAreas →
      st.availMetaAreaBrk.toNat + 4096 * st.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat)
    (_hBrkLim0 : st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat)
    (_hinit : st.initDone = 1) (_hring : st.freeMetaRing = []) (_havc0 : st.availMetaCount = 0) (_havPos : 0 < st.availMetaAreas)
    (_hwf : AllocMetaRegsWf rb0 rb),
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    let base := pl.atomAddr malloc_alloc_metaAtomId
    X86.Reaches cfg (base + 0x287#64)
      (X86.codeAt base slice ∗ ctxCallee ∗ X86.regsOwn rb ∗
       AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
         (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
       UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
       AllocatorExtraInv physAvail st)
      (AllocMetaCoreReturnPost vg false pl physAvail slotsAvail st rb0 retAddr cap)


/-- Continuation type of `allocMeta_mmap_12e`. -/
abbrev AllocMetaMmap12eType : Prop :=
  ∀ {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {ctxCallee : X86.SepProp} [X86.SepPersistent ctxCallee]
    {physAvail slotsAvail cap : Nat} {st : Pure.MallocngState}
    {rb0 rb : X86Regs} {retAddr : BitVec 64}
    (_hPl : MallocngX86Placement pl) (_hLh : AllocMetaLinkHyps pl)
    (_hMetaVma : st.availMetaAreas = 0 → 4096 * 2 ^ (st.metaAllocShift + 1) ≤ vg.maxVmaBytes)
    (_hSpecs : AllocMetaCalleeSpecs ⟨X86.Program.pureMem, onExit, oom, onFault⟩ vg pl ctxCallee)
    (_hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (_hcap128 : 128 ≤ cap) (_hcap264 : cap ≤ 2 ^ 64)
    (_hspAlign0 : rspAlignedEntry (rb0.readReg64 .rsp))
    (_hPhys4 : 4096 ≤ physAvail) (_hSlots2 : 2 ≤ slotsAvail)
    (_hInv : Pure.MallocngStateInv st) (_hVa : X86VaBounds st)
    (_hCap0 : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
      X86_MAX_HEAP_PHYS_INIT)
    (_hBrkLim0 : st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat)
    (_hinit : st.initDone = 1) (_hring : st.freeMetaRing = []) (_havc0 : st.availMetaCount = 0) (_hav0 : st.availMetaAreas = 0)
    (_hwf : AllocMetaRegsWf rb0 rb),
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    let base := pl.atomAddr malloc_alloc_metaAtomId
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    X86.Reaches cfg (base + 0x12e#64)
      (X86.codeAt base slice ∗ ctxCallee ∗ X86.regsOwn rb ∗
       AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
         (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
       X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
       X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full 0#64 ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 st.metaAllocShift) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st.metaAreaHead ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st.metaAreaTail ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full st.availMetaAreaBrk ∗
       u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
         ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
       u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
       X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
       X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
       X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
       X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full (-1#64) ∗
       sepList MetaSlot st.groups ∗
       sepList (GroupAt x86VmResources vg) st.groups ∗
       sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
       FreeMetaRingSep st.freeMetaRing ∗
       X86.brkOwn st.brkStart st.brkCur ∗
       SlabPool x86VmResources vg physAvail slotsAvail)
      (AllocMetaCoreReturnPost vg false pl physAvail slotsAvail st rb0 retAddr cap)


end VerifiedLibraries.MallocngX86.AllocMetaSlow
