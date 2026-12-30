/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import ProofLib.X86.Lowering.Placement
import ProofLib.X86.SymExec.StepShapes
import ProofLib.X86.Sep.Tactics

/-!
# x86-64 Stepping & Relocation Helpers (`VerifiedLibraries.CxxAbiX86.Proofs.StepHelpers`)

Internal single-step `X86.Reaches` lemmas, `CodeAtomLoaded` slice/relocation extractors,
`SysvPreserved` utilities, and the generic 5-byte `jmp rel32` trampoline theorem
(`tail_jmp_rel32_fnSpecAt`) shared across `NewDelete` and `GuardsAndAbort`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.CxxAbiX86.Helpers

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open scoped X86.SepNotation

/-! ## 1. Canonical SysV Calling Convention & Preservation Helpers -/

/-- Standard 6-argument System V AMD64 C calling convention (`rdi..r9 -> rax`, matching `ccSysv6`). -/
@[expose] def sysv6Cc : CallConv X86Loc :=
  mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9] [.gpr .rax]
    (List.replicate 6 (.int .w64)) [.int .w64]

theorem rsp_not_in_sysv6Cc_argLocs : X86Loc.gpr .rsp ∉ sysv6Cc.argLocs := by
  simp [sysv6Cc, mkX86Cc]

theorem sysvPreserved_of_same_calleeSaved {rb rb' : X86Regs}
    (hrsp : rb'.readReg64 .rsp = rb.readReg64 .rsp + 8#64) (hdf : rb'.rflags.df = rb.rflags.df)
    (hrbx : rb'.readReg64 .rbx = rb.readReg64 .rbx) (hrbp : rb'.readReg64 .rbp = rb.readReg64 .rbp)
    (hr12 : rb'.readReg64 .r12 = rb.readReg64 .r12) (hr13 : rb'.readReg64 .r13 = rb.readReg64 .r13)
    (hr14 : rb'.readReg64 .r14 = rb.readReg64 .r14) (hr15 : rb'.readReg64 .r15 = rb.readReg64 .r15) :
    SysvPreserved sysv6Cc rb rb' := by
  refine ⟨hrsp, hdf, fun loc hmem => ?_⟩
  simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [x86LocEnv, hrbx, hrbp, hr12, hr13, hr14, hr15]

theorem sysvPreserved_of_callee {rb rb1 rb2 rb3 : X86Regs}
    (h1 : rb1.readReg64 .rsp = rb.readReg64 .rsp - 8#64) (h1_df : rb1.rflags.df = rb.rflags.df)
    (h1_cs : ∀ loc ∈ sysv6Cc.preservedLocs, x86LocEnv rb1 loc = x86LocEnv rb loc)
    (hCallee : SysvPreserved sysv6Cc (rb1.writeReg64 .rsp (rb1.readReg64 .rsp - 8#64)) rb2)
    (h3 : rb3.readReg64 .rsp = rb2.readReg64 .rsp + 16#64) (h3_df : rb3.rflags.df = rb2.rflags.df)
    (h3_cs : ∀ loc ∈ sysv6Cc.preservedLocs, x86LocEnv rb3 loc = x86LocEnv rb2 loc) :
    SysvPreserved sysv6Cc rb rb3 := by
  refine ⟨?_, ?_, fun loc hmem => ?_⟩
  · have hsp1 : (rb1.writeReg64 .rsp (rb1.readReg64 .rsp - 8#64)).readReg64 .rsp =
        rb.readReg64 .rsp - 16#64 := by
      rw [show (rb1.writeReg64 .rsp (rb1.readReg64 .rsp - 8#64)).readReg64 .rsp =
            rb1.readReg64 .rsp - 8#64 from rfl, h1]; bv_omega
    rw [h3, hCallee.1, hsp1]; bv_omega
  · have hdf2 : rb2.rflags.df = rb1.rflags.df := hCallee.2.1
    rw [h3_df, hdf2, h1_df]
  · rw [h3_cs loc hmem, hCallee.2.2 loc hmem]
    have hne : loc ≠ .gpr .rsp := by
      simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [x86LocEnv_writeReg64_ne rb1 hne, h1_cs loc hmem]

/-! ## 2. Stack Bounds & Persistent Code-Atom Stepping -/

theorem bv64_add_ofNat (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem stackBytes_bounds {rsp : BitVec 64} {cap : Nat} (hpos : 0 < cap) :
    X86.stackBytes rsp cap ⊢ ⌜cap ≤ rsp.toNat ∧ cap ≤ 2 ^ 64⌝ := by
  refine X86.Entails.trans (X86.extract_pers (X86.stackBytes_length_le rsp cap)) ?_
  refine X86.pure_sepConj_elim_left fun h264 => ?_
  refine X86.Entails.trans (X86.stackBytes_va_bound hpos) (X86.pure_elim fun hva => X86.pure_intro ?_)
  have hlt := rsp.isLt
  have hlim : X86.X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl
  have hcap_lt : cap < 2 ^ 64 := by omega
  have hsub : (rsp - BitVec.ofNat 64 cap).toNat = (2 ^ 64 - cap + rsp.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt]
  by_cases hge : cap ≤ rsp.toNat
  · exact ⟨hge, h264⟩
  · have hmod : (2 ^ 64 - cap + rsp.toNat) % 2 ^ 64 = 2 ^ 64 - cap + rsp.toNat :=
      Nat.mod_eq_of_lt (by omega)
    rw [hsub, hmod, hlim] at hva; omega

theorem reaches_stackBytes_bounds {cfg : RunCfg} {pc rsp : BitVec 64} {cap : Nat}
    {R : X86.SepProp} {post : BitVec 64 → X86.SepProp} (hpos : 0 < cap)
    (h : cap ≤ rsp.toNat → cap ≤ 2 ^ 64 → X86.Reaches cfg pc (X86.stackBytes rsp cap ∗ R) post) :
    X86.Reaches cfg pc (X86.stackBytes rsp cap ∗ R) post := by
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.extract_pers (stackBytes_bounds hpos))) ?_
  rw [X86.sepConj_assoc]; exact X86.reaches_pure_elim fun hb => h hb.1 hb.2

theorem split_stackBytes_pre {cfg : RunCfg} {pc rsp : BitVec 64} {cap : Nat}
    {R : X86.SepProp} {post : BitVec 64 → X86.SepProp} (h8 : 8 ≤ cap) (h264 : cap ≤ 2 ^ 64)
    (hk : X86.Reaches cfg pc ((X86.stackBytes (rsp - 8#64) (cap - 8) ∗ X86.ptsToUninit (rsp - 8#64) 8) ∗ R) post) :
    X86.Reaches cfg pc (X86.stackBytes rsp cap ∗ R) post :=
  X86.Reaches.mono_pre (X86.sepConj_mono_left _ (by rw [X86.stackBytes_split_eq h8 h264]; exact X86.Entails.rfl)) hk

theorem reclaim_pushed_slot {cfg : RunCfg} {pc rsp v : BitVec 64} {cap : Nat}
    {P F : X86.SepProp} {post : BitVec 64 → X86.SepProp} (h8 : 8 ≤ cap) (h264 : cap ≤ 2 ^ 64)
    (hpre : P ⊢ (X86.stackBytes (rsp - 8#64) (cap - 8) ∗ X86.ptsToU64 (rsp - 8#64) .full v) ∗ F)
    (hk : X86.Reaches cfg pc (X86.stackBytes rsp cap ∗ F) post) :
    X86.Reaches cfg pc P post :=
  X86.Reaches.bupd_left
    (X86.Entails.trans hpre (X86.Entails.trans (X86.sepConj_mono_left _
      (X86.retSlot_pop_join (rsp := rsp) (retAddr := v) h8 h264)) (X86.bupd_frame_r _ _))) hk

theorem step_with_code {cfg : RunCfg} {pc nextPc : BitVec 64} {C P Q R : X86.SepProp}
    [X86.SepPersistent C] (hcode : C ⊢ P)
    (hstep : X86.Reaches cfg pc (P ∗ R) (fun pc' => ⌜pc' = nextPc⌝ ∗ Q)) :
    X86.Reaches cfg pc (C ∗ R) (fun pc' => ⌜pc' = nextPc⌝ ∗ C ∗ Q) := by
  have hdup : C ⊢ (C ∗ P) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup C)) (X86.sepConj_mono_right _ hcode)
  refine X86.Reaches.conseq (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm))
    (fun _ => by sep_perm) (X86.Reaches.frame C hstep)

theorem step_bind {cfg : RunCfg} {pc nextPc : BitVec 64} {C P Q R F Pre : X86.SepProp}
    {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C] (hcode : C ⊢ P)
    (hstep : X86.Reaches cfg pc (P ∗ R) (fun pc' => ⌜pc' = nextPc⌝ ∗ Q))
    (hpre : Pre ⊢ (C ∗ R ∗ F)) (hcont : X86.Reaches cfg nextPc (C ∗ Q ∗ F) post) :
    X86.Reaches cfg pc Pre post :=
  X86.Reaches.bind_at (X86.Reaches.conseq (X86.Entails.trans hpre (by sep_perm))
    (fun _ => by sep_perm) (X86.Reaches.frame F (step_with_code hcode hstep))) hcont

theorem reaches_of_codeAtomLoaded {cfg : RunCfg} {pc : BitVec 64} {atom : CodeAtom}
    {pl : LinkPlacement} {R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : ∀ slice : List (BitVec 8), codeAtomRealizesSlice atom pl slice = true →
      X86.Reaches cfg pc (X86.codeAt (pl.atomAddr atom.id) slice ∗ R) post) :
    X86.Reaches cfg pc (CodeAtomLoaded atom pl ∗ R) post := by
  have hsub := codeAtomLoaded_subslice (atom := atom) (pl := pl) (off := 0) (len := atom.bytes.length)
    (Nat.le_of_eq (Nat.zero_add _))
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hsub) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun slice => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜codeAtomRealizesSlice atom pl slice = true⌝ ∗
        (X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 0) ((slice.drop 0).take atom.bytes.length) ∗ R))) ?_
  refine X86.reaches_pure_elim fun hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  rw [show (slice.drop 0).take atom.bytes.length = slice by rw [List.drop_zero, ← hb.1, List.take_length],
      BitVec.add_zero]
  exact h slice hreal

theorem codeAt_atom_noReloc_eq {atom : CodeAtom} {pl : LinkPlacement}
    {slice sub : List (BitVec 8)} (hreal : codeAtomRealizesSlice atom pl slice = true)
    {off len : Nat} (hno : sliceHasNoReloc atom.relocs off len = true)
    (hoff : off + len ≤ atom.bytes.length) (heq : (atom.bytes.drop off).take len = sub) :
    X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) sub := by
  rw [← heq]; exact codeAt_atom_slice_of_noReloc hreal hno hoff

theorem codeAt_subslice_eq {base : BitVec 64} {bs sub : List (BitVec 8)} {off len : Nat}
    (hsub : off + len ≤ bs.length) (h264 : bs.length ≤ 2 ^ 64) (heq : (bs.drop off).take len = sub) :
    X86.codeAt base bs ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub := by
  rw [← heq]; exact ProofLib.X86.Lowering.codeAt_subslice hsub h264

/-- Finish a function at `ret` (`0xc3`), packing `SysvPreserved` and postcondition `PostRes`. -/
theorem finish_ret_step {cfg : RunCfg} {pc retAddr : BitVec 64} {cap : Nat}
    {C Pre PostRes : X86.SepProp} {postFun : X86Regs → X86.SepProp} {rb rbPre : X86Regs}
    [X86.SepPersistent C]
    (hext : cfg.prog.externAt? pc = none) (hcRet : C ⊢ X86.codeAt pc [0xc3#8])
    (hrsp : rbPre.readReg64 .rsp = rb.readReg64 .rsp)
    (hpres : SysvPreserved sysv6Cc rb (rbPre.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)))
    (hpre : Pre ⊢ (C ∗ X86.regsOwn rbPre ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗ PostRes))
    (hpost : PostRes ⊢ postFun (rbPre.writeReg64 .rsp (rb.readReg64 .rsp + 8#64))) :
    X86.Reaches cfg pc Pre
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ postFun rb') := by
  let rb' := rbPre.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)
  have hret : X86.Reaches cfg pc
      (X86.codeAt pc [0xc3#8] ∗ X86.regsOwn rbPre ∗ X86.retSlot (rb.readReg64 .rsp) retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr) := by
    have h := X86.step_ret (cfg := cfg) (pc := pc) (retAddr := retAddr) (rb := rbPre) (q := .full) hext
    rw [hrsp] at h; simpa [rb', X86.retSlot] using h
  refine X86.Reaches.conseq (X86.Entails.trans hpre (by sep_perm)) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes (rb.readReg64 .rsp) cap ∗ PostRes) (step_with_code hcRet hret))
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (⌜pc' = retAddr⌝ ∗ (X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ PostRes) ∗ C)) ?_
  refine X86.sepConj_mono_right _ (X86.Entails.trans (X86.sepConj_elim_left _ _) ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
  exact X86.pure_sepConj_intro_left hpres
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hpost)))

/-! ## 3. Five-Byte Relocated `call rel32` / `jmp rel32` Extraction -/

private theorem bv32_append_eq_word32OfBytesLE (b0 b1 b2 b3 : BitVec 8) :
    b3 ++ b2 ++ b1 ++ b0 = X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 := by
  unfold X86.Obj.word32OfBytesLE
  simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]

theorem decode_callRel_5 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xE8#8, b0, b1, b2, b3] =
      some (.callRel ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64), 5) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_jmpRel_5 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xE9#8, b0, b1, b2, b3] =
      some (.jmpRel ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64), 5) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem extract_plt32_5 {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice atom pl slice = true) {off : Nat} {op : BitVec 8} {sym : String}
    (hnoOp : sliceHasNoReloc atom.relocs off 1 = true) (hbyteOp : (atom.bytes.drop off).take 1 = [op])
    (hoff : off + 5 ≤ atom.bytes.length)
    (hr : { offset := off + 1, kind := .plt32, target := .sym sym false, addend := -4 } ∈ atom.relocs)
    (hnotTls : notTlsPaired atom.relocs { offset := off + 1, kind := .plt32, target := .sym sym false, addend := -4 }) :
    ∃ b0 b1 b2 b3 : BitVec 8,
      (X86.codeAt (pl.atomAddr atom.id) slice ⊢
        X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) [op, b0, b1, b2, b3]) ∧
      (pl.atomAddr atom.id + BitVec.ofNat 64 off + 5#64) +
        (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 = pl.symAddr sym := by
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = atom.bytes.length := hb.1
  have h264 : slice.length ≤ 2 ^ 64 := by have := hb.2.2; omega
  have hOpSlice : (slice.drop off).take 1 = [op] := by
    rw [codeAtomRealizesSlice_slice_eq hreal (sliceHasNoReloc_sound hnoOp), hbyteOp]
  have hrel := codeAtomRealizesSlice_pc32_plt32 hreal hr (Or.inr rfl) hnotTls
  have hlen4 : ((slice.drop (off + 1)).take 4).length = 4 := by
    rw [List.length_take, List.length_drop]; omega
  rcases ht : (slice.drop (off + 1)).take 4 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · simp [ht] at hlen4
  · simp [ht] at hlen4
  · simp [ht] at hlen4
  · simp [ht] at hlen4
  · cases rest with
    | cons _ _ => simp [ht] at hlen4
    | nil =>
      have hw : X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 = X86.Obj.word32OfBytesLE slice (off + 1) := by
        unfold X86.Obj.word32OfBytesLE
        have hget : ∀ k < 4, slice.getD (off + 1 + k) 0#8 = [b0, b1, b2, b3].getD k 0#8 := fun k hk => by
          have := congrArg (fun l => l.getD k 0#8) ht
          simpa [List.getD, List.getElem?_take, hk, List.getElem?_drop] using this
        have g0 := hget 0 (by omega); simp only [Nat.add_zero] at g0
        rw [g0, hget 1 (by omega), hget 2 (by omega), hget 3 (by omega)]
      have htake5 : (slice.drop off).take 5 = [op, b0, b1, b2, b3] := by
        rw [show (5 : Nat) = 1 + 4 from rfl, List.take_add, List.drop_drop, hOpSlice, ht]; rfl
      refine ⟨b0, b1, b2, b3, codeAt_subslice_eq (by omega) h264 htake5, ?_⟩
      have haddr := hrel.2.2.2 (off + 5)
      simp only [LinkPlacement.codeTargetBase, LinkPlacement.isUndefWeakTarget,
        Bool.false_eq_true, ↓reduceIte, LinkPlacement.targetBase] at haddr
      rw [show (-4 : Int) + (((off + 5 : Nat) : Int) - ((off + 1 : Nat) : Int)) = 0 by omega,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at haddr
      rw [hw, bv64_add_ofNat]; exact haddr

/-! ## 4. Single-Step Rules for `CxxAbiX86` Instructions -/

theorem step_jmp_rel {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.jmpRel disp, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length + disp⌝ ∗ X86.regsOwn rb) :=
  X86.Reaches.step_pure_det hext hpos hle15 hdec fun _ hst hrip hrb => by
    subst hrip; subst hrb; exact ⟨hst, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_jcc_rel {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {cc : CondCode} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.jccRel cc disp, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = if evalCond cc rb.rflags then pc + BitVec.ofNat 64 bs.length + disp
                         else pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb) :=
  X86.Reaches.step_pure_det hext hpos hle15 hdec fun _ hst hrip hrb => by
    subst hrip; subst hrb; exact ⟨hst, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_reg64_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.reg src), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (rb.readReg64 src))) :=
  X86.Reaches.step_pure_det hext hpos hle15 hdec fun _ hst hrip hrb => by
    subst hrip; subst hrb
    refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [execInstPure, execInstWithSvc, EvalResult.pure, readOperand, writeRmOperand,
      CpuState.writeRegSize, CpuState.readRegSize, X86Regs.ofState, X86Regs.writeReg64,
      X86Regs.readReg64, CpuState.readReg64, CpuState.writeReg64, CpuState.setRip]

theorem step_xor_eax_eax {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) :
    let rb' := { rb.writeReg64 .rax 0#64 with rflags := (computeLogicFlags .D32 0#64 rb.rflags.df).1 }
    X86.Reaches cfg pc (X86.codeAt pc [0x31#8, 0xc0#8] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
        ∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) := by
  intro rb'
  refine X86.Reaches.step_pure hext (by decide) (by decide)
    (inst := .alu .xor .D32 (.reg .rax) (.reg .rax)) (by decide) fun _ hst hrip hrb => ?_
  subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [rb', execInstPure, execInstWithSvc, evalAlu, readOperand, readRmOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize, CpuState.writeReg32, CpuState.setRFlags,
    CpuState.setRip, opSizeMask, X86Regs.ofState, X86Regs.writeReg64]

theorem step_cmp_reg64_imm1 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs} (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.reg r) (.imm 1#64), bs.length)) :
    let rb' := { rb with rflags := (computeSub .Q64 (rb.readReg64 r) 1#64 false rb.rflags.df).2 }
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb') := by
  intro rb'
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun _ hst hrip hrb => ?_
  subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [rb', execInstPure, execInstWithSvc, evalAlu, readOperand, readRmOperand,
    CpuState.readRegSize, CpuState.readReg64, CpuState.setRFlags, CpuState.setRip,
    opSizeMask, X86Regs.ofState, X86Regs.readReg64]

theorem step_adc_reg64_imm0 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs} (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .adc .Q64 (.reg r) (.imm 0#64), bs.length)) :
    let pair := computeAdd .Q64 (rb.readReg64 r) 0#64 rb.rflags.cf rb.rflags.df
    let rb' := { rb.writeReg64 r pair.1 with rflags := pair.2 }
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb') := by
  intro pair rb'
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun _ hst hrip hrb => ?_
  subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [rb', pair, execInstPure, execInstWithSvc, evalAlu, readOperand, readRmOperand,
    writeRmOperand, CpuState.readRegSize, CpuState.writeRegSize, CpuState.readReg64,
    CpuState.writeReg64, CpuState.setRFlags, CpuState.setRip, opSizeMask,
    X86Regs.ofState, X86Regs.readReg64, X86Regs.writeReg64]

theorem step_test_reg64_self {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs} (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .Q64 (.reg r) (.reg r), bs.length)) :
    let rb' := { rb with rflags := (computeLogicFlags .Q64 (rb.readReg64 r) rb.rflags.df).1 }
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) := by
  intro rb'
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hst hrip hrb => ?_
  subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hand : (s.regs.get r &&& 18446744073709551615#64) = s.regs.get r := by
    rw [show (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
  simp [rb', execInstPure, execInstWithSvc, evalTest, readOperand, readRmOperand,
    CpuState.readRegSize, CpuState.readReg64, CpuState.setRFlags, CpuState.setRip,
    opSizeMask, X86Regs.ofState, X86Regs.readReg64, hand]

theorem step_cmp_mem8_rdi_imm0 {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs} {q : Dfrac} {b : BitVec 8}
    (hext : cfg.prog.externAt? pc = none) :
    let rb' := { rb with rflags := (computeSub .B8 (b.zeroExtend 64) 0#64 false rb.rflags.df).2 }
    X86.Reaches cfg pc
      (X86.codeAt pc [0x80#8, 0x3f#8, 0x00#8] ∗ X86.regsOwn rb ∗ X86.ptsTo (rb.readReg64 .rdi) q [b])
      (fun pc' => ⌜pc' = pc + 3#64⌝ ∗ X86.regsOwn rb' ∗ X86.ptsTo (rb.readReg64 .rdi) q [b]) := by
  intro rb'
  refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_)
    (X86.Reaches.step_mem_read (cfg := cfg) (pc := pc) (nextPc := pc + 3#64)
      (addr := rb.readReg64 .rdi) (bs := [0x80#8, 0x3f#8, 0x00#8])
      (inst := .alu .cmp .B8 (.mem { base := some .rdi }) (.imm 0#64))
      (rb := rb) (rb' := rb') (q := q) (memBs := [b]) (ug := 0#16) (uf := RFlagsMask.none)
      hext (by decide) (by decide) (by decide) fun s hst hrip hrb hcan hmem => ?_)
  · refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rbFinal => ?_
    rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hag => ?_
    rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl
  · subst hrip; subst hrb
    have hcan1 : s.mem.canRead (s.readReg64 .rdi) 1 = true := hcan
    have hb0 : s.mem.read8 (s.readReg64 .rdi) = b := by
      simpa [X86Regs.ofState, X86Regs.readReg64, CpuState.readReg64] using hmem 0 (by simp)
    have hread : readOpSize s.mem .B8 (s.readReg64 .rdi) = some (b.zeroExtend 64) := by
      simp [readOpSize, hcan1, hb0]
    have haddr : evalAddr s { base := some .rdi } 3 = s.readReg64 .rdi := by
      simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
    have hev : X86.execInstPure (.alu .cmp .B8 (.mem { base := some .rdi }) (.imm 0#64)) 3 s =
        EvalResult.pure ((s.setRFlags (computeSub .B8 (b.zeroExtend 64) 0#64 false s.rflags.df).2).setRip
          (s.rip + 3#64)) := by
      simp [execInstPure, execInstWithSvc, evalAlu, EvalResult.pure, readOperand, readRmOperand, haddr, hread]
    dsimp only [List.length_cons, List.length_nil, Nat.zero_add]; rw [hev]
    exact ⟨hst, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_sete_al {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) :
    let rb' := rb.writeReg8 .al (if rb.rflags.zf then 1#8 else 0#8)
    X86.Reaches cfg pc (X86.codeAt pc [0x0f#8, 0x94#8, 0xc0#8] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + 3#64⌝ ∗ X86.regsOwn rb') := by
  intro rb'
  refine X86.Reaches.step_pure_det hext (by decide) (by decide)
    (inst := .setcc .e (.reg8 .al)) (by decide) fun s hst hrip hrb => ?_
  subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases hzf : s.rflags.zf <;>
    simp [rb', hzf, execInstPure, execInstWithSvc, EvalResult.pure, evalCond, writeRmOperand,
      CpuState.writeReg8, CpuState.setRip, X86Regs.ofState, X86Regs.writeReg8]

theorem step_mov_mem8_rdi_imm1 {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs} {bOld : BitVec 8}
    (hext : cfg.prog.externAt? pc = none) :
    X86.Reaches cfg pc
      (X86.codeAt pc [0xc6#8, 0x07#8, 0x01#8] ∗ X86.regsOwn rb ∗ X86.ptsTo (rb.readReg64 .rdi) .full [bOld])
      (fun pc' => ⌜pc' = pc + 3#64⌝ ∗ X86.regsOwn rb ∗ X86.ptsTo (rb.readReg64 .rdi) .full [1#8]) := by
  refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_)
    (X86.Reaches.step_mem_write_ptsTo (cfg := cfg) (pc := pc) (nextPc := pc + 3#64)
      (addr := rb.readReg64 .rdi) (bs := [0xc6#8, 0x07#8, 0x01#8])
      (inst := .mov .B8 (.mem { base := some .rdi }) (.imm 1#64))
      (rb := rb) (rb' := rb) (bsOld := [bOld]) (bsNew := [1#8]) (ug := 0#16) (uf := RFlagsMask.none)
      hext (by decide) (by decide) (by decide) rfl fun s hst hrip hrb hcan _ _ => ?_)
  · refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rbFinal => ?_
    rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hag => ?_
    rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl
  · subst hrip; subst hrb
    have hcan1 : s.mem.canWrite (s.readReg64 .rdi) 1 = true := hcan
    have haddr : evalAddr s { base := some .rdi } 3 = s.readReg64 .rdi := by
      simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
    have hwr : writeOpSize s.mem .B8 (s.readReg64 .rdi) (1#64 &&& opSizeMask .B8) =
        some (s.mem.write8 (s.readReg64 .rdi) 1#8) := by simp [writeOpSize, hcan1, opSizeMask]
    have hev : X86.execInstPure (.mov .B8 (.mem { base := some .rdi }) (.imm 1#64)) 3 s =
        EvalResult.pure ((s.setMem (s.mem.write8 (s.readReg64 .rdi) 1#8)).setRip (s.rip + 3#64)) := by
      simp [execInstPure, execInstWithSvc, readOperand, writeRmOperand, haddr, hwr]
    dsimp only [List.length_cons, List.length_nil, Nat.zero_add]; rw [hev]
    refine ⟨hst, rfl, rfl, fun a => ?_, fun a => ?_, fun i hi => ?_, fun a ha => ?_, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [EvalResult.pure, CpuState.setMem, CpuState.setRip, AsmCore.Mem.write8, AsmCore.Mem.perm]
      by_cases hEq : a = s.readReg64 .rdi
      · subst hEq; simp only [↓reduceIte]; cases s.mem.cells (s.readReg64 .rdi) with
        | none => rfl | some c => rcases c with ⟨m, _⟩; cases m <;> rfl
      · simp [hEq]
    · simp only [EvalResult.pure, CpuState.setMem, CpuState.setRip, AsmCore.Mem.write8, AsmCore.Mem.isAnon]
      by_cases hEq : a = s.readReg64 .rdi
      · subst hEq; simp only [↓reduceIte]; cases s.mem.cells (s.readReg64 .rdi) with
        | none => rfl | some c => rcases c with ⟨m, _⟩; cases m with | none => rfl | some pv => rcases pv with ⟨_, _⟩; rfl
      · simp [hEq]
    · have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simp only [EvalResult.pure, CpuState.setMem, CpuState.setRip, AsmCore.Mem.write8,
        AsmCore.Mem.read8, AsmCore.Mem.isLazyFree, X86Regs.ofState, X86Regs.readReg64,
        CpuState.readReg64, BitVec.add_zero, ↓reduceIte, List.getElem_cons_zero, and_true]
      cases s.mem.cells (s.regs.get .rdi) with
      | none => rfl | some c => rcases c with ⟨m, _⟩; cases m with | none => rfl | some pv => rcases pv with ⟨_, _⟩; rfl
    · have hne : a ≠ s.readReg64 .rdi := fun hEq => by
        subst hEq; simp [X86Regs.ofState, X86Regs.readReg64, CpuState.readReg64] at ha
      simp [EvalResult.pure, CpuState.setMem, CpuState.setRip, AsmCore.Mem.write8, hne]

/-! ## 5. Arithmetic, `agreeExcept`, & Generic `jmp rel32` Trampoline -/

theorem clamp_nonzero_of_cmp_adc (x : BitVec 64) :
    (computeAdd .Q64 x 0#64 (computeSub .Q64 x 1#64 false false).2.cf false).1 =
      if x = 0#64 then 1#64 else x := by
  simp only [computeAdd, computeSub, opSizeMask, OpSize.bits]
  by_cases hx : x = 0#64
  · subst hx; decide
  · have hne0 : x.toNat ≠ 0 := fun h0 => hx (BitVec.eq_of_toNat_eq h0)
    simp only [hx, ↓reduceIte, show (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 from rfl,
      BitVec.and_allOnes, BitVec.toNat_ofNat]
    simp [hne0]

theorem agreeExcept_af_preserves {rb rb' : X86Regs}
    (h : X86Regs.agreeExcept 0#16 { af := true } rb rb') :
    rb'.regs = rb.regs ∧ rb'.xmms = rb.xmms ∧ rb'.mxcsr = rb.mxcsr ∧
    rb'.rflags.df = rb.rflags.df ∧ rb'.rflags.zf = rb.rflags.zf ∧ rb'.rflags.cf = rb.rflags.cf := by
  rcases h with ⟨hregs, hxmms, ⟨hcf, _, _, hzf, _, _, hdf⟩, hmx, _⟩
  refine ⟨?_, hxmms, hmx, hdf.symm, (hzf rfl).symm, (hcf rfl).symm⟩
  apply RegFile.ext
  all_goals first
    | exact (hregs .rax rfl).symm | exact (hregs .rcx rfl).symm | exact (hregs .rdx rfl).symm
    | exact (hregs .rbx rfl).symm | exact (hregs .rsp rfl).symm | exact (hregs .rbp rfl).symm
    | exact (hregs .rsi rfl).symm | exact (hregs .rdi rfl).symm | exact (hregs .r8 rfl).symm
    | exact (hregs .r9 rfl).symm | exact (hregs .r10 rfl).symm | exact (hregs .r11 rfl).symm
    | exact (hregs .r12 rfl).symm | exact (hregs .r13 rfl).symm | exact (hregs .r14 rfl).symm
    | exact (hregs .r15 rfl).symm

/-- Lift any `FnSpecAt` contract for `pl.symAddr targetSym` across a 5-byte `jmp targetSym`
    trampoline atom (`[0xe9, 0, 0, 0, 0]` with a single `R_X86_64_PLT32` relocation at offset `1`). -/
theorem tail_jmp_rel32_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {atom : CodeAtom} {targetSym : String} {spec : FnSpec}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hbytes : atom.bytes = [0xe9#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    (hrel : atom.relocs = [{ offset := 1, kind := .plt32, target := .sym targetSym false, addend := -4 }])
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hcallee : FnSpecAt cfg (pl.symAddr targetSym) ctx spec) :
    FnSpecAt cfg (pl.atomAddr atom.id) ctx spec := by
  intro rb retAddr cap hsp hdf hcap
  have hext : cfg.prog.externAt? (pl.atomAddr atom.id) = none := by rw [hprog]; rfl
  have hdup : ctx ⊢ (CodeAtomLoaded atom pl ∗ ctx) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hcode)
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  obtain ⟨b0, b1, b2, b3, hcode5, htgt⟩ := extract_plt32_5 (op := 0xe9#8) (off := 0) (sym := targetSym)
    hreal (by rw [hrel]; simp [sliceHasNoReloc, relocSpanStart, relocSpanEnd, relocWidth, X86.Obj.RelocKind.isGotPcRel])
    (by rw [hbytes]; decide) (by rw [hbytes]; decide) (by rw [hrel]; simp)
    (by intro r1 hr1; rw [hrel] at hr1; simp at hr1; subst hr1; simp)
  rw [BitVec.add_zero] at hcode5 htgt
  have hstep := step_jmp_rel (cfg := cfg) (pc := pl.atomAddr atom.id)
    (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
    (bs := [0xe9#8, b0, b1, b2, b3]) (rb := rb) hext (by simp) (by simp) (decode_jmpRel_5 b0 b1 b2 b3)
  rw [show BitVec.ofNat 64 ([0xe9#8, b0, b1, b2, b3] : List (BitVec 8)).length = 5#64 from rfl, htgt] at hstep
  refine X86.Reaches.trans
    (X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ hcode5) (by sep_perm))
      (X86.Reaches.frame
        (ctx ∗ tlsRes spec.tls ∗ x86V4Arch.ditInv spec.lm ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ spec.spec.pre (readCallConvArgs spec.cc rb)) hstep))
    fun pc1 => ?_
  rw [X86.sepConj_assoc]; refine X86.reaches_pure_elim fun hpc1 => ?_; rw [hpc1]
  exact X86.Reaches.mono_pre (by sep_perm) (hcallee rb retAddr cap hsp hdf hcap)

end VerifiedLibraries.CxxAbiX86.Helpers

end
