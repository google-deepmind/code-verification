/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRustX86.Proofs.Spec
import VerifiedLibraries.MuslRustX86.Proofs.StepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.Leaves
import ProofLib.X86.Sep.Tactics

/-!
# Verified x86-64 Rust-Sysroot Musl `getauxval` (`VerifiedLibraries.MuslRustX86.Proofs.Getauxval`)

Proves `getauxval_fnSpecAt` for `getauxvalAtom` (`getauxval(type)` / `__getauxval(type)`),
covering all three paths:
1. `type = AT_SECURE (23)`: reads `__libc.secure` (`__libc + 2`) via `movsbq` and returns it;
2. `type ≠ 23`, found in `AuxvMem auxvPtr pairs`: returns the matching value without modifying `errno`;
3. `type ≠ 23`, not found: calls `___errno_location`, stores `ENOENT = 2`, and returns `0`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRustX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslRustX86.Helpers
open scoped X86.SepNotation

private theorem bv64_and_allOnes (x : BitVec 64) : x &&& 0xffffffffffffffff#64 = x := by
  change x &&& BitVec.allOnes 64 = x
  exact BitVec.and_allOnes

private theorem computeSub_df (sz : OpSize) (a b : BitVec 64) (borrow df : Bool) :
    (computeSub sz a b borrow df).2.df = df := by
  simp [computeSub]

private theorem computeAdd_df (sz : OpSize) (a b : BitVec 64) (carry df : Bool) :
    (computeAdd sz a b carry df).2.df = df := by
  simp [computeAdd]

private theorem getauxval_epilogue {cfg : RunCfg} {base : BitVec 64} {slice : List (BitVec 8)}
    {rb rbE : X86Regs} {retAddr retVal : BitVec 64} {cap : Nat}
    {PostR DropR : X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hcap : 16 ≤ cap) (h264 : cap ≤ 2 ^ 64)
    (hc61 : X86.codeAt base slice ⊢ X86.codeAt (base + 61#64) [0x4c#8, 0x89#8, 0xe0#8])
    (hc64 : X86.codeAt base slice ⊢ X86.codeAt (base + 64#64) [0x41#8, 0x5c#8])
    (hc66 : X86.codeAt base slice ⊢ X86.codeAt (base + 66#64) [0xc3#8])
    (hrspE : rbE.readReg64 .rsp = rb.readReg64 .rsp - 8#64)
    (hr12E : rbE.readReg64 .r12 = retVal)
    (hdfE : rbE.rflags.df = rb.rflags.df)
    (hbxE : rbE.readReg64 .rbx = rb.readReg64 .rbx)
    (hbpE : rbE.readReg64 .rbp = rb.readReg64 .rbp)
    (hr13E : rbE.readReg64 .r13 = rb.readReg64 .r13)
    (hr14E : rbE.readReg64 .r14 = rb.readReg64 .r14)
    (hr15E : rbE.readReg64 .r15 = rb.readReg64 .r15) :
    X86.Reaches cfg (base + 61#64)
      (X86.codeAt base slice ∗ X86.regsOwn rbE ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp - 16#64) (cap - 8 - 8) ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 16#64) 8 ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 8#64) .full (rb.readReg64 .r12) ∗ PostR ∗ DropR)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          ⌜readCallConvRets sysv6Cc rb' = [.int .w64 retVal]⌝ ∗ PostR) := by
  let rsp := rb.readReg64 .rsp
  let rsp1 := rsp - 8#64
  let rsp2 := rsp - 16#64
  have hr2 : rsp1 - 8#64 = rsp2 := bv64_sub_sub_8 rsp 8
  have hrsp10 : rsp1 + 8#64 = rsp := BitVec.sub_add_cancel _ _
  let rbE1 := rbE.writeReg64 .rax retVal
  refine step_bind hc61 (step_mov64_eq (cfg := cfg) (pc := base + 61#64) (pcNext := base + 64#64)
    (bs := [0x4c#8, 0x89#8, 0xe0#8]) (dst := .rax) (src := .r12) (rb := rbE) (rb' := rbE1)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) hr12E rfl) (by sep_perm) ?_
  let rbE2 := (rbE1.writeReg64 .rsp rsp).writeReg64 .r12 (rb.readReg64 .r12)
  have hPop : X86.Reaches cfg (base + 64#64)
      (X86.codeAt (base + 64#64) [0x41#8, 0x5c#8] ∗ X86.regsOwn rbE1 ∗
        X86.ptsToU64 rsp1 .full (rb.readReg64 .r12))
      (fun pc' => ⌜pc' = base + 66#64⌝ ∗ X86.regsOwn rbE2 ∗
        X86.ptsToU64 rsp1 .full (rb.readReg64 .r12)) := by
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 64#64) (bs := [0x41#8, 0x5c#8])
      (dst := .r12) (rb := rbE1) (q := .full) (v := rb.readReg64 .r12)
      (hext _) (by decide) (by decide) (by decide)
    have hsp1 : rbE1.readReg64 .rsp = rsp1 := hrspE
    dsimp only at h; rw [hsp1, hrsp10] at h; simpa [rbE2, bv64_add_ofNat] using h
  refine step_bind hc64 hPop (by sep_perm) ?_
  refine join_uninit_slot (rsp := rsp1) (cap := cap - 8) (by omega) (by omega) (by rw [hr2]; sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp) (v := rb.readReg64 .r12) (cap := cap) (by omega) h264 (by sep_perm) ?_
  let rbE3 := rbE2.writeReg64 .rsp (rsp + 8#64)
  have hRet : X86.Reaches cfg (base + 66#64)
      (X86.codeAt (base + 66#64) [0xc3#8] ∗ X86.regsOwn rbE2 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rbE3 ∗ X86.retSlot rsp retAddr) := by
    have hr2' : rbE2.readReg64 .rsp = rsp := rfl
    have h := step_ret (cfg := cfg) (pc := base + 66#64) (retAddr := retAddr) (rb := rbE2) (q := .full) (hext _)
    rw [hr2'] at h; simpa [rbE3, X86.retSlot] using h
  refine X86.Reaches.conseq (by dsimp only [X86.retSlot]; sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes rsp cap ∗ PostR ∗ DropR) (step_with_code hc66 hRet))
  have hpresE : SysvPreserved sysv6Cc rb rbE3 :=
    sysvPreserved_of_same_calleeSaved rfl hdfE hbxE hbpE rfl hr13E hr14E hr15E
  have hretsE : readCallConvRets sysv6Cc rbE3 = [.int .w64 retVal] := rfl
  refine finish_fnSpec_post
    (PostFn := fun rbOut => ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 retVal]⌝ ∗ PostR)
    (Drop := X86.codeAt base slice ∗ DropR) hpresE ?_
  rw [hretsE]
  refine X86.Entails.trans (by dsimp only [rsp, X86.retSlot]; sep_perm :
      _ ⊢ ((⌜pc' = retAddr⌝ ∗ X86.regsOwn rbE3 ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ X86.emp ∗ PostR) ∗
        (X86.codeAt base slice ∗ DropR))) ?_
  refine X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.pure_intro rfl))))))

private theorem getauxval_notfound {cfg : RunCfg} {pl : LinkPlacement}
    {base : BitVec 64} {slice : List (BitVec 8)}
    {rb rbL : X86Regs} {retAddr tp libc auxvPtr ptr : BitVec 64} {secureByte : BitVec 8}
    {cap : Nat} {e0 e1 e2 e3 : BitVec 8}
    (hprog : cfg.prog = X86.Program.pureMem)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false)
    (hcap : 16 ≤ cap) (hcapRsp : cap ≤ (rb.readReg64 .rsp).toNat) (h264 : cap ≤ 2 ^ 64)
    (hEW : X86.Obj.word32OfBytesLE [e0, e1, e2, e3] 0 = X86.Obj.word32OfBytesLE slice 51)
    (hTgtErrno : (base + BitVec.ofNat 64 55) + (X86.Obj.word32OfBytesLE slice 51).signExtend 64 =
      pl.atomAddr errno_locationAtomId)
    (hc15 : X86.codeAt base slice ⊢ X86.codeAt (base + 15#64) [0x4c#8, 0x8b#8, 0x20#8])
    (hc18 : X86.codeAt base slice ⊢ X86.codeAt (base + 18#64) [0x4d#8, 0x85#8, 0xe4#8])
    (hc21 : X86.codeAt base slice ⊢ X86.codeAt (base + 21#64) [0x74#8, 0x1b#8])
    (hc50 : X86.codeAt base slice ⊢ X86.codeAt (base + 50#64) [0xe8#8, e0, e1, e2, e3])
    (hc55 : X86.codeAt base slice ⊢ X86.codeAt (base + 55#64) [0xc7#8, 0x00#8, 0x02#8, 0x00#8, 0x00#8, 0x00#8])
    (hc61 : X86.codeAt base slice ⊢ X86.codeAt (base + 61#64) [0x4c#8, 0x89#8, 0xe0#8])
    (hc64 : X86.codeAt base slice ⊢ X86.codeAt (base + 64#64) [0x41#8, 0x5c#8])
    (hc66 : X86.codeAt base slice ⊢ X86.codeAt (base + 66#64) [0xc3#8])
    (haxL : rbL.readReg64 .rax = ptr)
    (hspL : rbL.readReg64 .rsp = rb.readReg64 .rsp - 8#64)
    (hdfL : rbL.rflags.df = rb.rflags.df)
    (hbxL : rbL.readReg64 .rbx = rb.readReg64 .rbx)
    (hbpL : rbL.readReg64 .rbp = rb.readReg64 .rbp)
    (hr13L : rbL.readReg64 .r13 = rb.readReg64 .r13)
    (hr14L : rbL.readReg64 .r14 = rb.readReg64 .r14)
    (hr15L : rbL.readReg64 .r15 = rb.readReg64 .r15) :
    X86.Reaches cfg (base + 15#64)
      (X86.codeAt base slice ∗ CodeAtomLoaded errno_locationAtom pl ∗
        tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
        X86.regsOwn rbL ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp - 16#64) (cap - 8 - 8) ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 16#64) 8 ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 8#64) .full (rb.readReg64 .r12) ∗
        X86.ptsTo (libc + 2#64) .discarded [secureByte] ∗
        X86.ptsToU64 (libc + 8#64) .discarded auxvPtr ∗
        X86.ptsToU64 ptr .discarded 0#64 ∗ ErrnoOwn tp)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsTo (libc + 2#64) .discarded [secureByte] ∗
          X86.ptsToU64 (libc + 8#64) .discarded auxvPtr ∗
          X86.ptsToU64 ptr .discarded 0#64 ∗
          ⌜readCallConvRets sysv6Cc rb' = [.int .w64 0#64]⌝ ∗
          TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x34#64) .full 2#32) := by
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let rsp := rb.readReg64 .rsp
  let rsp1 := rsp - 8#64
  let rsp2 := rsp - 16#64
  have hr2 : rsp1 - 8#64 = rsp2 := bv64_sub_sub_8 rsp 8
  let rbL1 := rbL.writeReg64 .r12 0#64
  have hl0 : X86.Reaches cfg (base + 15#64)
      (X86.codeAt (base + 15#64) [0x4c#8, 0x8b#8, 0x20#8] ∗ X86.regsOwn rbL ∗
        X86.ptsToU64 ptr .discarded 0#64)
      (fun pc' => ⌜pc' = base + 18#64⌝ ∗ X86.regsOwn rbL1 ∗ X86.ptsToU64 ptr .discarded 0#64) := by
    have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 15#64) (disp := 0#64)
      (bs := [0x4c#8, 0x8b#8, 0x20#8]) (dst := .r12) (base := .rax) (rb := rbL)
      (q := .discarded) (v := 0#64) (hext _) (by decide) (by decide) (by decide)
    have ha : rbL.readReg64 .rax + 0#64 = ptr := by rw [BitVec.add_zero]; exact haxL
    dsimp only at h; rw [ha] at h; simpa [rbL1, bv64_add_ofNat] using h
  refine step_bind hc15 hl0 (by sep_perm) ?_
  refine step_bind_exists_pure hc18 (step_test_reg64_self (cfg := cfg) (pc := base + 18#64)
    (bs := [0x4d#8, 0x85#8, 0xe4#8]) (r := .r12) (rb := rbL1)
    (hext _) (by decide) (by decide) (by decide)) (by sep_perm) fun rbL2 hag2 => ?_
  have hje0 : evalCond .e rbL2.rflags = true := by
    dsimp only [evalCond]; rw [agreeExcept_af_zf hag2]
    have hr12 : rbL1.readReg64 .r12 = 0#64 := rfl
    change ((rbL1.readReg64 .r12 &&& opSizeMask .Q64) == 0#64) = true
    rw [hr12]; rfl
  have hl2 : X86.Reaches cfg (base + 21#64)
      (X86.codeAt (base + 21#64) [0x74#8, 0x1b#8] ∗ X86.regsOwn rbL2)
      (fun pc' => ⌜pc' = base + 50#64⌝ ∗ X86.regsOwn rbL2) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 21#64) (disp := 0x1b#64)
      (bs := [0x74#8, 0x1b#8]) (cc := .e) (rb := rbL2) (hext _) (by decide) (by decide) (by decide)
    simpa [hje0, bv64_add_ofNat] using h
  dsimp only [List.length_cons, List.length_nil]
  rw [bv64_add_ofNat]
  refine step_bind hc21 hl2 (by sep_perm) ?_
  have hrsp2 : rbL2.readReg64 .rsp = rsp1 := by rw [agreeExcept_af_regs hag2]; exact hspL
  have hdf2 : rbL2.rflags.df = false := by rw [agreeExcept_af_df hag2]; exact hdfL.trans hdf
  let rbL3 := rbL2.writeReg64 .rsp rsp2
  have hCallE : X86.Reaches cfg (base + 50#64)
      (X86.codeAt (base + 50#64) [0xe8#8, e0, e1, e2, e3] ∗ X86.regsOwn rbL2 ∗ X86.ptsToUninit rsp2 8)
      (fun pc' => ⌜pc' = pl.atomAddr errno_locationAtomId⌝ ∗ X86.regsOwn rbL3 ∗ X86.retSlot rsp2 (base + 55#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 50#64)
      (disp := (X86.Obj.word32OfBytesLE [e0, e1, e2, e3] 0).signExtend 64)
      (bs := [0xe8#8, e0, e1, e2, e3]) (rb := rbL2) (hext _) (by simp) (by simp) (decode_callRel_5 e0 e1 e2 e3)
    dsimp only [List.length_cons, List.length_nil] at h
    have hsp : rbL2.readReg64 .rsp - 8#64 = rsp2 := by rw [hrsp2]; exact hr2
    rw [hsp, hEW, bv64_add_ofNat, hTgtErrno] at h; simpa [rbL3, X86.retSlot] using h
  refine step_bind hc50 hCallE (by sep_perm) ?_
  have hAlign2 : X86.rspAlignedEntry rsp2 := by
    unfold X86.rspAlignedEntry at halign ⊢
    change rsp.toNat % 16 = 8 at halign
    have hrspGe : 16 ≤ rsp.toNat := by change 16 ≤ (rb.readReg64 .rsp).toNat; omega
    have hsub : rsp2.toNat = rsp.toNat - 16 := bv64_toNat_sub_of_le hrspGe
    omega
  have hErrRun := errno_location_fnSpecAt (cfg := cfg) (pl := pl) (tp := tp) hprog
    rbL3 (base + 55#64) (cap - 8 - 8) hAlign2 hdf2 (Nat.zero_le _)
  have hrsp3_eq : rbL3.readReg64 .rsp = rsp2 := rfl
  rw [hrsp3_eq] at hErrRun
  dsimp only [errnoLocationFnSpec, ErrnoOwn, ErrnoSlot, tlsRes] at hErrRun ⊢
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ((∃ₛ ev : BitVec 32, X86.ptsToU32 (tp + 0x34#64) .full ev) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun ev => ?_
  refine X86.Reaches.bind_at (X86.Reaches.conseq (by sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame (X86.codeAt base slice ∗ X86.retSlot rsp retAddr ∗
      X86.ptsToU64 rsp1 .full (rb.readReg64 .r12) ∗ X86.ptsTo (libc + 2#64) .discarded [secureByte] ∗
      X86.ptsToU64 (libc + 8#64) .discarded auxvPtr ∗ X86.ptsToU64 ptr .discarded 0#64 ∗
      X86.ptsToU32 (tp + 0x34#64) .full ev) hErrRun)) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rbL4 : X86Regs, ⌜SysvPreserved sysv6Cc rbL3 rbL4⌝ ∗ X86.regsOwn rbL4 ∗
        X86.retSlot rsp2 (base + 55#64) ∗ X86.stackBytes rsp2 (cap - 8 - 8) ∗
        ⌜readCallConvRets sysv6Cc rbL4 = [.int .w64 (tp + 0x34#64)]⌝ ∗ TlsSelfPtr tp) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rbL4 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜SysvPreserved sysv6Cc rbL3 rbL4⌝ ∗ ⌜readCallConvRets sysv6Cc rbL4 = [.int .w64 (tp + 0x34#64)]⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres4 => X86.reaches_pure_elim fun hret4 => ?_
  have hrax4 : rbL4.readReg64 .rax = tp + 0x34#64 := by
    rw [readCallConvRets_sysv6] at hret4; injection hret4 with h0; injection h0
  have hrsp4 : rbL4.readReg64 .rsp = rsp1 := by
    have h := hpres4.1; change rbL4.readReg64 .rsp = rsp2 + 8#64 at h
    rw [h]; apply BitVec.eq_of_toNat_eq
    simp only [rsp2, rsp1, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hl55 : X86.Reaches cfg (base + 55#64)
      (X86.codeAt (base + 55#64) [0xc7#8, 0x00#8, 0x02#8, 0x00#8, 0x00#8, 0x00#8] ∗
        X86.regsOwn rbL4 ∗ X86.ptsToU32 (tp + 0x34#64) .full ev)
      (fun pc' => ⌜pc' = base + 61#64⌝ ∗ X86.regsOwn rbL4 ∗ X86.ptsToU32 (tp + 0x34#64) .full 2#32) := by
    have h := step_mov_mem32_imm_ptsTo (cfg := cfg) (pc := base + 55#64) (disp := 0#64) (imm := 2#64)
      (bs := [0xc7#8, 0x00#8, 0x02#8, 0x00#8, 0x00#8, 0x00#8]) (base := .rax) (rb := rbL4) (vOld := ev)
      (hext _) (by decide) (by decide) (by decide)
    have ha : rbL4.readReg64 .rax + 0#64 = tp + 0x34#64 := by rw [BitVec.add_zero]; exact hrax4
    dsimp only at h; rw [ha] at h; simpa [bv64_add_ofNat] using h
  refine step_bind hc55 hl55 (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.retSlot rsp2 (base + 55#64) ∗ _)) ?_
  refine X86.Reaches.bupd_left (X86.Entails.trans
    (X86.sepConj_mono_left _ (by dsimp only [X86.retSlot, X86.ptsToU64]; exact X86.ptsTo_to_uninit rsp2 (AsmCore.leBytes64 (base + 55#64))))
    (X86.bupd_frame_r _ _)) ?_
  change X86.Reaches _ _ (X86.ptsToUninit rsp2 8 ∗ _) _
  have hcal4 : ∀ rCal : Reg64, rCal ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] →
      rbL4.readReg64 rCal = rbL2.readReg64 rCal := by
    intro rCal hmem
    have h := hpres4.2.2 (.gpr rCal) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    have h' : rbL4.readReg64 rCal = rbL3.readReg64 rCal := by injection h
    rw [h']; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hEp := getauxval_epilogue (cfg := cfg) (base := base) (slice := slice)
    (rb := rb) (rbE := rbL4) (retAddr := retAddr) (retVal := 0#64) (cap := cap)
    (PostR := X86.ptsTo (libc + 2#64) .discarded [secureByte] ∗ X86.ptsToU64 (libc + 8#64) .discarded auxvPtr ∗
      X86.ptsToU64 ptr .discarded 0#64 ∗ TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x34#64) .full 2#32)
    (DropR := X86.emp)
    hext hcap h264 hc61 hc64 hc66 hrsp4
    (by rw [hcal4 .r12 (by simp), agreeExcept_af_regs hag2]; rfl)
    (by rw [hpres4.2.1]; exact hdf2.trans hdf.symm)
    (by rw [hcal4 .rbx (by simp), agreeExcept_af_regs hag2]; exact hbxL)
    (by rw [hcal4 .rbp (by simp), agreeExcept_af_regs hag2]; exact hbpL)
    (by rw [hcal4 .r13 (by simp), agreeExcept_af_regs hag2]; exact hr13L)
    (by rw [hcal4 .r14 (by simp), agreeExcept_af_regs hag2]; exact hr14L)
    (by rw [hcal4 .r15 (by simp), agreeExcept_af_regs hag2]; exact hr15L)
  refine X86.Reaches.conseq (X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_emp _).symm) (by sep_perm)) (fun pc' => ?_) hEp
  refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rb' => X86.Entails.trans ?_ (X86.sepExists_intro _ rb'))
  sep_perm

private theorem decode_mov_r12_rax_0 :
    X86.decode [0x4c#8, 0x8b#8, 0x20#8] = some (.mov .Q64 (.reg .r12) (.mem (baseDispAddr .rax 0#64)), 3) := by decide

private theorem decode_test_r12_r12 :
    X86.decode [0x4d#8, 0x85#8, 0xe4#8] = some (.test .Q64 (.reg .r12) (.reg .r12), 3) := by decide

private theorem decode_cmp_r12_rdi :
    X86.decode [0x49#8, 0x39#8, 0xfc#8] = some (.alu .cmp .Q64 (.reg .r12) (.reg .rdi), 3) := by decide

private theorem decode_mov_r12_rax_8 :
    X86.decode [0x4c#8, 0x8b#8, 0x60#8, 0x08#8] = some (.mov .Q64 (.reg .r12) (.mem (baseDispAddr .rax 8#64)), 4) := by decide

private theorem decode_add_rax_16 :
    X86.decode [0x48#8, 0x83#8, 0xc0#8, 0x10#8] = some (.alu .add .Q64 (.reg .rax) (.imm 16#64), 4) := by decide

private theorem decode_jmp_neg19 :
    X86.decode [0xeb#8, 0xed#8] = some (.jmpRel 0xffffffffffffffed#64, 2) := by decide

private theorem getauxval_cons_found {cfg : RunCfg} {pl : LinkPlacement}
    {base : BitVec 64} {slice : List (BitVec 8)}
    {rb rbL3 : X86Regs} {retAddr tp libc auxvPtr key ptr : BitVec 64} {secureByte : BitVec 8}
    {cap : Nat} {kv : BitVec 64 × BitVec 64} {rest : List (BitVec 64 × BitVec 64)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hcap : 16 ≤ cap) (h264 : cap ≤ 2 ^ 64)
    (hc26 : X86.codeAt base slice ⊢ X86.codeAt (base + 26#64) [0x74#8, 0x10#8])
    (hc44 : X86.codeAt base slice ⊢ X86.codeAt (base + 44#64) [0x4c#8, 0x8b#8, 0x60#8, 0x08#8])
    (hc48 : X86.codeAt base slice ⊢ X86.codeAt (base + 48#64) [0xeb#8, 0x0b#8])
    (hc61 : X86.codeAt base slice ⊢ X86.codeAt (base + 61#64) [0x4c#8, 0x89#8, 0xe0#8])
    (hc64 : X86.codeAt base slice ⊢ X86.codeAt (base + 64#64) [0x41#8, 0x5c#8])
    (hc66 : X86.codeAt base slice ⊢ X86.codeAt (base + 66#64) [0xc3#8])
    (hkne0 : kv.1 ≠ 0#64) (hMatch : kv.1 = key)
    (hjeM : evalCond .e rbL3.rflags = true)
    (hrax : rbL3.readReg64 .rax = ptr)
    (hrsp : rbL3.readReg64 .rsp = rb.readReg64 .rsp - 8#64)
    (hdf : rbL3.rflags.df = rb.rflags.df)
    (hbx : rbL3.readReg64 .rbx = rb.readReg64 .rbx)
    (hbp : rbL3.readReg64 .rbp = rb.readReg64 .rbp)
    (hr13 : rbL3.readReg64 .r13 = rb.readReg64 .r13)
    (hr14 : rbL3.readReg64 .r14 = rb.readReg64 .r14)
    (hr15 : rbL3.readReg64 .r15 = rb.readReg64 .r15) :
    X86.Reaches cfg (base + 26#64)
      (X86.codeAt base slice ∗ CodeAtomLoaded errno_locationAtom pl ∗
        tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
        X86.regsOwn rbL3 ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp - 16#64) (cap - 8 - 8) ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 16#64) 8 ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 8#64) .full (rb.readReg64 .r12) ∗
        X86.ptsTo (libc + 2#64) .discarded [secureByte] ∗
        X86.ptsToU64 (libc + 8#64) .discarded auxvPtr ∗
        X86.ptsToU64 ptr .discarded kv.1 ∗ X86.ptsToU64 (ptr + 8#64) .discarded kv.2 ∗
        AuxvMem (ptr + 16#64) rest ∗ ErrnoOwn tp)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsTo (libc + 2#64) .discarded [secureByte] ∗
          X86.ptsToU64 (libc + 8#64) .discarded auxvPtr ∗
          AuxvMem ptr (kv :: rest) ∗
          match auxvLookup key (kv :: rest) with
          | some v => ⌜readCallConvRets sysv6Cc rb' = [.int .w64 v]⌝ ∗ ErrnoOwn tp
          | none =>
            ⌜readCallConvRets sysv6Cc rb' = [.int .w64 0#64]⌝ ∗
            TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x34#64) .full 2#32) := by
  have hl4 : X86.Reaches cfg (base + 26#64)
      (X86.codeAt (base + 26#64) [0x74#8, 0x10#8] ∗ X86.regsOwn rbL3)
      (fun pc' => ⌜pc' = base + 44#64⌝ ∗ X86.regsOwn rbL3) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 26#64) (disp := 0x10#64)
      (bs := [0x74#8, 0x10#8]) (cc := .e) (rb := rbL3) (hext _) (by decide) (by decide) (by decide)
    simpa [hjeM, bv64_add_ofNat] using h
  refine step_bind hc26 hl4 (by sep_perm) ?_
  let rbL4 := rbL3.writeReg64 .r12 kv.2
  have hl5 : X86.Reaches cfg (base + 44#64)
      (X86.codeAt (base + 44#64) [0x4c#8, 0x8b#8, 0x60#8, 0x08#8] ∗
        X86.regsOwn rbL3 ∗ X86.ptsToU64 (ptr + 8#64) .discarded kv.2)
      (fun pc' => ⌜pc' = base + 48#64⌝ ∗ X86.regsOwn rbL4 ∗ X86.ptsToU64 (ptr + 8#64) .discarded kv.2) := by
    have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 44#64) (disp := 8#64)
      (bs := [0x4c#8, 0x8b#8, 0x60#8, 0x08#8]) (dst := .r12) (base := .rax) (rb := rbL3)
      (q := .discarded) (v := kv.2) (hext _) (by decide) (by decide) decode_mov_r12_rax_8
    have ha : rbL3.readReg64 .rax + 8#64 = ptr + 8#64 := by rw [hrax]
    dsimp only at h; rw [ha] at h; simpa [rbL4, bv64_add_ofNat] using h
  refine step_bind hc44 hl5 (by sep_perm) ?_
  have hl6 : X86.Reaches cfg (base + 48#64)
      (X86.codeAt (base + 48#64) [0xeb#8, 0x0b#8] ∗ X86.regsOwn rbL4)
      (fun pc' => ⌜pc' = base + 61#64⌝ ∗ X86.regsOwn rbL4) := by
    have h := step_jmp_rel (cfg := cfg) (pc := base + 48#64) (disp := 0x0b#64)
      (bs := [0xeb#8, 0x0b#8]) (rb := rbL4) (hext _) (by decide) (by decide) (by decide)
    simpa [bv64_add_ofNat] using h
  refine step_bind hc48 hl6 (by sep_perm) ?_
  have hEp := getauxval_epilogue (cfg := cfg) (base := base) (slice := slice)
    (rb := rb) (rbE := rbL4) (retAddr := retAddr) (retVal := kv.2) (cap := cap)
    (PostR := X86.ptsTo (libc + 2#64) .discarded [secureByte] ∗ X86.ptsToU64 (libc + 8#64) .discarded auxvPtr ∗
      X86.ptsToU64 ptr .discarded kv.1 ∗ X86.ptsToU64 (ptr + 8#64) .discarded kv.2 ∗
      AuxvMem (ptr + 16#64) rest ∗ ErrnoOwn tp)
    (DropR := CodeAtomLoaded errno_locationAtom pl ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased)
    hext hcap h264 hc61 hc64 hc66 hrsp rfl hdf hbx hbp hr13 hr14 hr15
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) hEp
  dsimp only [AuxvMem, auxvLookup]
  simp only [hMatch, ite_true]
  have hkne0' : key ≠ 0#64 := hMatch ▸ hkne0
  refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rb' => X86.Entails.trans ?_ (X86.sepExists_intro _ rb'))
  refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_intro hkne0')) ?_
  sep_perm

private theorem getauxval_cons_next {cfg : RunCfg} {pl : LinkPlacement}
    {base : BitVec 64} {slice : List (BitVec 8)}
    {rb rbL3 : X86Regs} {retAddr tp libc auxvPtr key ptr : BitVec 64} {secureByte : BitVec 8}
    {cap : Nat} {kv : BitVec 64 × BitVec 64} {rest : List (BitVec 64 × BitVec 64)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hc26 : X86.codeAt base slice ⊢ X86.codeAt (base + 26#64) [0x74#8, 0x10#8])
    (hc28 : X86.codeAt base slice ⊢ X86.codeAt (base + 28#64) [0x48#8, 0x83#8, 0xc0#8, 0x10#8])
    (hc32 : X86.codeAt base slice ⊢ X86.codeAt (base + 32#64) [0xeb#8, 0xed#8])
    (ih : ∀ (rbN : X86Regs),
      rbN.readReg64 .rax = ptr + 16#64 →
      rbN.readReg64 .rdi = key →
      rbN.readReg64 .rsp = rb.readReg64 .rsp - 8#64 →
      rbN.rflags.df = rb.rflags.df →
      rbN.readReg64 .rbx = rb.readReg64 .rbx →
      rbN.readReg64 .rbp = rb.readReg64 .rbp →
      rbN.readReg64 .r13 = rb.readReg64 .r13 →
      rbN.readReg64 .r14 = rb.readReg64 .r14 →
      rbN.readReg64 .r15 = rb.readReg64 .r15 →
      X86.Reaches cfg (base + 15#64)
        (X86.codeAt base slice ∗ CodeAtomLoaded errno_locationAtom pl ∗
          tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
          X86.regsOwn rbN ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp - 16#64) (cap - 8 - 8) ∗
          X86.ptsToUninit (rb.readReg64 .rsp - 16#64) 8 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 8#64) .full (rb.readReg64 .r12) ∗
          X86.ptsTo (libc + 2#64) .discarded [secureByte] ∗
          X86.ptsToU64 (libc + 8#64) .discarded auxvPtr ∗
          AuxvMem (ptr + 16#64) rest ∗ ErrnoOwn tp)
        (fun pc' => ⌜pc' = retAddr⌝ ∗
          ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗
            X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
            X86.ptsTo (libc + 2#64) .discarded [secureByte] ∗
            X86.ptsToU64 (libc + 8#64) .discarded auxvPtr ∗
            AuxvMem (ptr + 16#64) rest ∗
            match auxvLookup key rest with
            | some v => ⌜readCallConvRets sysv6Cc rb' = [.int .w64 v]⌝ ∗ ErrnoOwn tp
            | none =>
              ⌜readCallConvRets sysv6Cc rb' = [.int .w64 0#64]⌝ ∗
              TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x34#64) .full 2#32))
    (hkne0 : kv.1 ≠ 0#64) (hMatch : kv.1 ≠ key)
    (hjeM : evalCond .e rbL3.rflags = false)
    (hrax : rbL3.readReg64 .rax = ptr)
    (hrdi : rbL3.readReg64 .rdi = key)
    (hrsp : rbL3.readReg64 .rsp = rb.readReg64 .rsp - 8#64)
    (hdf : rbL3.rflags.df = rb.rflags.df)
    (hbx : rbL3.readReg64 .rbx = rb.readReg64 .rbx)
    (hbp : rbL3.readReg64 .rbp = rb.readReg64 .rbp)
    (hr13 : rbL3.readReg64 .r13 = rb.readReg64 .r13)
    (hr14 : rbL3.readReg64 .r14 = rb.readReg64 .r14)
    (hr15 : rbL3.readReg64 .r15 = rb.readReg64 .r15) :
    X86.Reaches cfg (base + 26#64)
      (X86.codeAt base slice ∗ CodeAtomLoaded errno_locationAtom pl ∗
        tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
        X86.regsOwn rbL3 ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp - 16#64) (cap - 8 - 8) ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 16#64) 8 ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 8#64) .full (rb.readReg64 .r12) ∗
        X86.ptsTo (libc + 2#64) .discarded [secureByte] ∗
        X86.ptsToU64 (libc + 8#64) .discarded auxvPtr ∗
        X86.ptsToU64 ptr .discarded kv.1 ∗ X86.ptsToU64 (ptr + 8#64) .discarded kv.2 ∗
        AuxvMem (ptr + 16#64) rest ∗ ErrnoOwn tp)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsTo (libc + 2#64) .discarded [secureByte] ∗
          X86.ptsToU64 (libc + 8#64) .discarded auxvPtr ∗
          AuxvMem ptr (kv :: rest) ∗
          match auxvLookup key (kv :: rest) with
          | some v => ⌜readCallConvRets sysv6Cc rb' = [.int .w64 v]⌝ ∗ ErrnoOwn tp
          | none =>
            ⌜readCallConvRets sysv6Cc rb' = [.int .w64 0#64]⌝ ∗
            TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x34#64) .full 2#32) := by
  have hl4 : X86.Reaches cfg (base + 26#64)
      (X86.codeAt (base + 26#64) [0x74#8, 0x10#8] ∗ X86.regsOwn rbL3)
      (fun pc' => ⌜pc' = base + 28#64⌝ ∗ X86.regsOwn rbL3) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 26#64) (disp := 0x10#64)
      (bs := [0x74#8, 0x10#8]) (cc := .e) (rb := rbL3) (hext _) (by decide) (by decide) (by decide)
    simpa [hjeM, bv64_add_ofNat] using h
  refine step_bind hc26 hl4 (by sep_perm) ?_
  obtain ⟨rf4, hrf4⟩ : ∃ rf4, rf4 = (computeAdd .Q64 ptr 16#64 false rbL3.rflags.df).2 := ⟨_, rfl⟩
  let rbL4 := (rbL3.writeReg64 .rax (ptr + 16#64)).setRFlags rf4
  have hl5 : X86.Reaches cfg (base + 28#64)
      (X86.codeAt (base + 28#64) [0x48#8, 0x83#8, 0xc0#8, 0x10#8] ∗ X86.regsOwn rbL3)
      (fun pc' => ⌜pc' = base + 32#64⌝ ∗ X86.regsOwn rbL4) := by
    have h := step_add_reg64_imm (cfg := cfg) (pc := base + 28#64) (imm := 16#64)
      (bs := [0x48#8, 0x83#8, 0xc0#8, 0x10#8]) (r := .rax) (rb := rbL3)
      (hext _) (by decide) (by decide) decode_add_rax_16
    rw [hrax, ← hrf4] at h; simpa [rbL4, bv64_add_ofNat] using h
  refine step_bind hc28 hl5 (by sep_perm) ?_
  have hl6 : X86.Reaches cfg (base + 32#64)
      (X86.codeAt (base + 32#64) [0xeb#8, 0xed#8] ∗ X86.regsOwn rbL4)
      (fun pc' => ⌜pc' = base + 15#64⌝ ∗ X86.regsOwn rbL4) := by
    have h := step_jmp_rel (cfg := cfg) (pc := base + 32#64) (disp := 0xffffffffffffffed#64)
      (bs := [0xeb#8, 0xed#8]) (rb := rbL4) (hext _) (by decide) (by decide) decode_jmp_neg19
    have hpc : base + 32#64 + BitVec.ofNat 64 [0xeb#8, 0xed#8].length + 0xffffffffffffffed#64 = base + 15#64 := by
      dsimp only [List.length_cons, List.length_nil]
      rw [BitVec.add_assoc, BitVec.add_assoc]
      exact congrArg (base + ·) (by decide)
    rw [hpc] at h; exact h
  refine step_bind hc32 hl6 (by sep_perm) ?_
  have hdf_4 : rbL4.rflags.df = rb.rflags.df := by
    change rf4.df = rb.rflags.df
    rw [hrf4, computeAdd_df]; exact hdf
  have hIh := ih rbL4 rfl hrdi hrsp hdf_4 hbx hbp hr13 hr14 hr15
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.ptsToU64 ptr .discarded kv.1 ∗ X86.ptsToU64 (ptr + 8#64) .discarded kv.2) hIh)
  dsimp only [AuxvMem, auxvLookup]
  simp only [hMatch, ite_false]
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
  refine X86.sepConj_mono_right _ ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.sepExists_elim fun rb' => X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
  refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_intro hkne0)) ?_
  sep_perm

private theorem getauxval_cons {cfg : RunCfg} {pl : LinkPlacement}
    {base : BitVec 64} {slice : List (BitVec 8)}
    {rb rbL : X86Regs} {retAddr tp libc auxvPtr key ptr : BitVec 64} {secureByte : BitVec 8}
    {cap : Nat} {kv : BitVec 64 × BitVec 64} {rest : List (BitVec 64 × BitVec 64)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hcap : 16 ≤ cap) (h264 : cap ≤ 2 ^ 64)
    (hc15 : X86.codeAt base slice ⊢ X86.codeAt (base + 15#64) [0x4c#8, 0x8b#8, 0x20#8])
    (hc18 : X86.codeAt base slice ⊢ X86.codeAt (base + 18#64) [0x4d#8, 0x85#8, 0xe4#8])
    (hc21 : X86.codeAt base slice ⊢ X86.codeAt (base + 21#64) [0x74#8, 0x1b#8])
    (hc23 : X86.codeAt base slice ⊢ X86.codeAt (base + 23#64) [0x49#8, 0x39#8, 0xfc#8])
    (hc26 : X86.codeAt base slice ⊢ X86.codeAt (base + 26#64) [0x74#8, 0x10#8])
    (hc28 : X86.codeAt base slice ⊢ X86.codeAt (base + 28#64) [0x48#8, 0x83#8, 0xc0#8, 0x10#8])
    (hc32 : X86.codeAt base slice ⊢ X86.codeAt (base + 32#64) [0xeb#8, 0xed#8])
    (hc44 : X86.codeAt base slice ⊢ X86.codeAt (base + 44#64) [0x4c#8, 0x8b#8, 0x60#8, 0x08#8])
    (hc48 : X86.codeAt base slice ⊢ X86.codeAt (base + 48#64) [0xeb#8, 0x0b#8])
    (hc61 : X86.codeAt base slice ⊢ X86.codeAt (base + 61#64) [0x4c#8, 0x89#8, 0xe0#8])
    (hc64 : X86.codeAt base slice ⊢ X86.codeAt (base + 64#64) [0x41#8, 0x5c#8])
    (hc66 : X86.codeAt base slice ⊢ X86.codeAt (base + 66#64) [0xc3#8])
    (ih : ∀ (rbN : X86Regs),
      rbN.readReg64 .rax = ptr + 16#64 →
      rbN.readReg64 .rdi = key →
      rbN.readReg64 .rsp = rb.readReg64 .rsp - 8#64 →
      rbN.rflags.df = rb.rflags.df →
      rbN.readReg64 .rbx = rb.readReg64 .rbx →
      rbN.readReg64 .rbp = rb.readReg64 .rbp →
      rbN.readReg64 .r13 = rb.readReg64 .r13 →
      rbN.readReg64 .r14 = rb.readReg64 .r14 →
      rbN.readReg64 .r15 = rb.readReg64 .r15 →
      X86.Reaches cfg (base + 15#64)
        (X86.codeAt base slice ∗ CodeAtomLoaded errno_locationAtom pl ∗
          tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
          X86.regsOwn rbN ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp - 16#64) (cap - 8 - 8) ∗
          X86.ptsToUninit (rb.readReg64 .rsp - 16#64) 8 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 8#64) .full (rb.readReg64 .r12) ∗
          X86.ptsTo (libc + 2#64) .discarded [secureByte] ∗
          X86.ptsToU64 (libc + 8#64) .discarded auxvPtr ∗
          AuxvMem (ptr + 16#64) rest ∗ ErrnoOwn tp)
        (fun pc' => ⌜pc' = retAddr⌝ ∗
          ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗
            X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
            X86.ptsTo (libc + 2#64) .discarded [secureByte] ∗
            X86.ptsToU64 (libc + 8#64) .discarded auxvPtr ∗
            AuxvMem (ptr + 16#64) rest ∗
            match auxvLookup key rest with
            | some v => ⌜readCallConvRets sysv6Cc rb' = [.int .w64 v]⌝ ∗ ErrnoOwn tp
            | none =>
              ⌜readCallConvRets sysv6Cc rb' = [.int .w64 0#64]⌝ ∗
              TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x34#64) .full 2#32))
    (haxL : rbL.readReg64 .rax = ptr)
    (hdiL : rbL.readReg64 .rdi = key)
    (hspL : rbL.readReg64 .rsp = rb.readReg64 .rsp - 8#64)
    (hdfL : rbL.rflags.df = rb.rflags.df)
    (hbxL : rbL.readReg64 .rbx = rb.readReg64 .rbx)
    (hbpL : rbL.readReg64 .rbp = rb.readReg64 .rbp)
    (hr13L : rbL.readReg64 .r13 = rb.readReg64 .r13)
    (hr14L : rbL.readReg64 .r14 = rb.readReg64 .r14)
    (hr15L : rbL.readReg64 .r15 = rb.readReg64 .r15) :
    X86.Reaches cfg (base + 15#64)
      (X86.codeAt base slice ∗ CodeAtomLoaded errno_locationAtom pl ∗
        tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
        X86.regsOwn rbL ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp - 16#64) (cap - 8 - 8) ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 16#64) 8 ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 8#64) .full (rb.readReg64 .r12) ∗
        X86.ptsTo (libc + 2#64) .discarded [secureByte] ∗
        X86.ptsToU64 (libc + 8#64) .discarded auxvPtr ∗
        AuxvMem ptr (kv :: rest) ∗ ErrnoOwn tp)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsTo (libc + 2#64) .discarded [secureByte] ∗
          X86.ptsToU64 (libc + 8#64) .discarded auxvPtr ∗
          AuxvMem ptr (kv :: rest) ∗
          match auxvLookup key (kv :: rest) with
          | some v => ⌜readCallConvRets sysv6Cc rb' = [.int .w64 v]⌝ ∗ ErrnoOwn tp
          | none =>
            ⌜readCallConvRets sysv6Cc rb' = [.int .w64 0#64]⌝ ∗
            TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x34#64) .full 2#32) := by
  dsimp only [AuxvMem]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜kv.1 ≠ 0#64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hkne0 => ?_
  let rbL1 := rbL.writeReg64 .r12 kv.1
  have hl0 : X86.Reaches cfg (base + 15#64)
      (X86.codeAt (base + 15#64) [0x4c#8, 0x8b#8, 0x20#8] ∗ X86.regsOwn rbL ∗
        X86.ptsToU64 ptr .discarded kv.1)
      (fun pc' => ⌜pc' = base + 18#64⌝ ∗ X86.regsOwn rbL1 ∗ X86.ptsToU64 ptr .discarded kv.1) := by
    have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 15#64) (disp := 0#64)
      (bs := [0x4c#8, 0x8b#8, 0x20#8]) (dst := .r12) (base := .rax) (rb := rbL)
      (q := .discarded) (v := kv.1) (hext _) (by decide) (by decide) decode_mov_r12_rax_0
    have ha : rbL.readReg64 .rax + 0#64 = ptr := by rw [BitVec.add_zero]; exact haxL
    dsimp only at h; rw [ha] at h; simpa [rbL1, bv64_add_ofNat] using h
  refine step_bind hc15 hl0 (by sep_perm) ?_
  refine step_bind_exists_pure hc18 (step_test_reg64_self (cfg := cfg) (pc := base + 18#64)
    (bs := [0x4d#8, 0x85#8, 0xe4#8]) (r := .r12) (rb := rbL1)
    (hext _) (by decide) (by decide) decode_test_r12_r12) (by sep_perm) fun rbL2 hag2 => ?_
  have hje0 : evalCond .e rbL2.rflags = false := by
    dsimp only [evalCond]; rw [agreeExcept_af_zf hag2]
    have hr12 : rbL1.readReg64 .r12 = kv.1 := rfl
    change ((rbL1.readReg64 .r12 &&& opSizeMask .Q64) == 0#64) = false
    rw [hr12]; simp [opSizeMask, bv64_and_allOnes, hkne0]
  have hl2 : X86.Reaches cfg (base + 21#64)
      (X86.codeAt (base + 21#64) [0x74#8, 0x1b#8] ∗ X86.regsOwn rbL2)
      (fun pc' => ⌜pc' = base + 23#64⌝ ∗ X86.regsOwn rbL2) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 21#64) (disp := 0x1b#64)
      (bs := [0x74#8, 0x1b#8]) (cc := .e) (rb := rbL2) (hext _) (by decide) (by decide) (by decide)
    simpa [hje0, bv64_add_ofNat] using h
  dsimp only [List.length_cons, List.length_nil]
  rw [bv64_add_ofNat]
  refine step_bind hc21 hl2 (by sep_perm) ?_
  have hr12_2 : rbL2.readReg64 .r12 = kv.1 := by rw [agreeExcept_af_regs hag2]; rfl
  have hrdi_2 : rbL2.readReg64 .rdi = key := by rw [agreeExcept_af_regs hag2]; exact hdiL
  have hrax_2 : rbL2.readReg64 .rax = ptr := by rw [agreeExcept_af_regs hag2]; exact haxL
  have hrsp_2 : rbL2.readReg64 .rsp = rb.readReg64 .rsp - 8#64 := by rw [agreeExcept_af_regs hag2]; exact hspL
  have hdf_2 : rbL2.rflags.df = rb.rflags.df := (agreeExcept_af_df hag2).trans hdfL
  have hbx_2 : rbL2.readReg64 .rbx = rb.readReg64 .rbx := by rw [agreeExcept_af_regs hag2]; exact hbxL
  have hbp_2 : rbL2.readReg64 .rbp = rb.readReg64 .rbp := by rw [agreeExcept_af_regs hag2]; exact hbpL
  have hr13_2 : rbL2.readReg64 .r13 = rb.readReg64 .r13 := by rw [agreeExcept_af_regs hag2]; exact hr13L
  have hr14_2 : rbL2.readReg64 .r14 = rb.readReg64 .r14 := by rw [agreeExcept_af_regs hag2]; exact hr14L
  have hr15_2 : rbL2.readReg64 .r15 = rb.readReg64 .r15 := by rw [agreeExcept_af_regs hag2]; exact hr15L
  obtain ⟨rf3, hrf3⟩ : ∃ rf3, rf3 = (computeSub .Q64 kv.1 key false rbL2.rflags.df).2 := ⟨_, rfl⟩
  let rbL3 := rbL2.setRFlags rf3
  have hdf_3 : rbL3.rflags.df = rb.rflags.df := by
    change rf3.df = rb.rflags.df
    rw [hrf3, computeSub_df]; exact hdf_2
  have hl3 : X86.Reaches cfg (base + 23#64)
      (X86.codeAt (base + 23#64) [0x49#8, 0x39#8, 0xfc#8] ∗ X86.regsOwn rbL2)
      (fun pc' => ⌜pc' = base + 26#64⌝ ∗ X86.regsOwn rbL3) := by
    have h := step_cmp_reg64_reg64 (cfg := cfg) (pc := base + 23#64)
      (bs := [0x49#8, 0x39#8, 0xfc#8]) (lhs := .r12) (rhs := .rdi) (rb := rbL2)
      (hext _) (by decide) (by decide) decode_cmp_r12_rdi
    rw [hr12_2, hrdi_2, ← hrf3] at h; simpa [rbL3, bv64_add_ofNat] using h
  refine step_bind hc23 hl3 (by sep_perm) ?_
  by_cases hMatch : kv.1 = key
  · have hjeM : evalCond .e rbL3.rflags = true := by
      change evalCond .e rf3 = true
      rw [hrf3, evalCond_je_subFlags]; simp [hMatch]
    exact X86.Reaches.mono_pre (by sep_perm)
      (getauxval_cons_found (pl := pl) hext hcap h264 hc26 hc44 hc48 hc61 hc64 hc66
        hkne0 hMatch hjeM hrax_2 hrsp_2 hdf_3 hbx_2 hbp_2 hr13_2 hr14_2 hr15_2)
  · have hjeM : evalCond .e rbL3.rflags = false := by
      change evalCond .e rf3 = false
      rw [hrf3, evalCond_je_subFlags]; simp [hMatch]
    exact X86.Reaches.mono_pre (by sep_perm)
      (getauxval_cons_next (pl := pl) hext hc26 hc28 hc32 ih
        hkne0 hMatch hjeM hrax_2 hrdi_2 hrsp_2 hdf_3 hbx_2 hbp_2 hr13_2 hr14_2 hr15_2)

private theorem getauxval_loop {cfg : RunCfg} {pl : LinkPlacement}
    {base : BitVec 64} {slice : List (BitVec 8)}
    {rb : X86Regs} {retAddr tp libc auxvPtr key : BitVec 64} {secureByte : BitVec 8}
    {cap : Nat} {e0 e1 e2 e3 : BitVec 8}
    (hprog : cfg.prog = X86.Program.pureMem)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false)
    (hcap : 16 ≤ cap) (hcapRsp : cap ≤ (rb.readReg64 .rsp).toNat) (h264 : cap ≤ 2 ^ 64)
    (hEW : X86.Obj.word32OfBytesLE [e0, e1, e2, e3] 0 = X86.Obj.word32OfBytesLE slice 51)
    (hTgtErrno : (base + BitVec.ofNat 64 55) + (X86.Obj.word32OfBytesLE slice 51).signExtend 64 =
      pl.atomAddr errno_locationAtomId)
    (hc15 : X86.codeAt base slice ⊢ X86.codeAt (base + 15#64) [0x4c#8, 0x8b#8, 0x20#8])
    (hc18 : X86.codeAt base slice ⊢ X86.codeAt (base + 18#64) [0x4d#8, 0x85#8, 0xe4#8])
    (hc21 : X86.codeAt base slice ⊢ X86.codeAt (base + 21#64) [0x74#8, 0x1b#8])
    (hc23 : X86.codeAt base slice ⊢ X86.codeAt (base + 23#64) [0x49#8, 0x39#8, 0xfc#8])
    (hc26 : X86.codeAt base slice ⊢ X86.codeAt (base + 26#64) [0x74#8, 0x10#8])
    (hc28 : X86.codeAt base slice ⊢ X86.codeAt (base + 28#64) [0x48#8, 0x83#8, 0xc0#8, 0x10#8])
    (hc32 : X86.codeAt base slice ⊢ X86.codeAt (base + 32#64) [0xeb#8, 0xed#8])
    (hc44 : X86.codeAt base slice ⊢ X86.codeAt (base + 44#64) [0x4c#8, 0x8b#8, 0x60#8, 0x08#8])
    (hc48 : X86.codeAt base slice ⊢ X86.codeAt (base + 48#64) [0xeb#8, 0x0b#8])
    (hc50 : X86.codeAt base slice ⊢ X86.codeAt (base + 50#64) [0xe8#8, e0, e1, e2, e3])
    (hc55 : X86.codeAt base slice ⊢ X86.codeAt (base + 55#64) [0xc7#8, 0x00#8, 0x02#8, 0x00#8, 0x00#8, 0x00#8])
    (hc61 : X86.codeAt base slice ⊢ X86.codeAt (base + 61#64) [0x4c#8, 0x89#8, 0xe0#8])
    (hc64 : X86.codeAt base slice ⊢ X86.codeAt (base + 64#64) [0x41#8, 0x5c#8])
    (hc66 : X86.codeAt base slice ⊢ X86.codeAt (base + 66#64) [0xc3#8]) :
    ∀ (rem : List (BitVec 64 × BitVec 64)) (ptr : BitVec 64) (rbL : X86Regs),
      rbL.readReg64 .rax = ptr →
      rbL.readReg64 .rdi = key →
      rbL.readReg64 .rsp = rb.readReg64 .rsp - 8#64 →
      rbL.rflags.df = rb.rflags.df →
      rbL.readReg64 .rbx = rb.readReg64 .rbx →
      rbL.readReg64 .rbp = rb.readReg64 .rbp →
      rbL.readReg64 .r13 = rb.readReg64 .r13 →
      rbL.readReg64 .r14 = rb.readReg64 .r14 →
      rbL.readReg64 .r15 = rb.readReg64 .r15 →
      X86.Reaches cfg (base + 15#64)
        (X86.codeAt base slice ∗ CodeAtomLoaded errno_locationAtom pl ∗
          tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
          X86.regsOwn rbL ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp - 16#64) (cap - 8 - 8) ∗
          X86.ptsToUninit (rb.readReg64 .rsp - 16#64) 8 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 8#64) .full (rb.readReg64 .r12) ∗
          X86.ptsTo (libc + 2#64) .discarded [secureByte] ∗
          X86.ptsToU64 (libc + 8#64) .discarded auxvPtr ∗
          AuxvMem ptr rem ∗ ErrnoOwn tp)
        (fun pc' => ⌜pc' = retAddr⌝ ∗
          ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗
            X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
            X86.ptsTo (libc + 2#64) .discarded [secureByte] ∗
            X86.ptsToU64 (libc + 8#64) .discarded auxvPtr ∗
            AuxvMem ptr rem ∗
            match auxvLookup key rem with
            | some v => ⌜readCallConvRets sysv6Cc rb' = [.int .w64 v]⌝ ∗ ErrnoOwn tp
            | none =>
              ⌜readCallConvRets sysv6Cc rb' = [.int .w64 0#64]⌝ ∗
              TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x34#64) .full 2#32) := by
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  intro rem
  induction rem with
  | nil =>
    intro ptr rbL haxL _ hspL hdfL hbxL hbpL hr13L hr14L hr15L
    exact getauxval_notfound hprog halign hdf hcap hcapRsp h264 hEW hTgtErrno
      hc15 hc18 hc21 hc50 hc55 hc61 hc64 hc66
      haxL hspL hdfL hbxL hbpL hr13L hr14L hr15L
  | cons kv rest ih =>
    intro ptr rbL haxL hdiL hspL hdfL hbxL hbpL hr13L hr14L hr15L
    exact getauxval_cons hext hcap h264
      hc15 hc18 hc21 hc23 hc26 hc28 hc32 hc44 hc48 hc61 hc64 hc66
      (ih (ptr + 16#64))
      haxL hdiL hspL hdfL hbxL hbpL hr13L hr14L hr15L

/-- `getauxval(key)` against post-init `__libc` (`__libc.secure`, `__libc.auxv`) and
    `AuxvMem auxvPtr pairs`. -/
theorem getauxval_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    {tp auxvPtr key : BitVec 64} {secureByte : BitVec 8}
    {pairs : List (BitVec 64 × BitVec 64)}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hLibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false)
    (hErrnoAddr : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtomId)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false) :
    FnSpecAt cfg (pl.atomAddr getauxvalAtomId)
      (CodeAtomLoaded getauxvalAtom pl ∗ CodeAtomLoaded errno_locationAtom pl)
      (getauxvalFnSpec tp (pl.symAddr "__libc") auxvPtr key secureByte pairs) := by
  intro rb retAddr cap halign hdf hcap
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr getauxvalAtomId
  let rsp := rb.readReg64 .rsp
  let libc := pl.symAddr "__libc"
  dsimp only [getauxvalFnSpec] at hcap ⊢
  rw [readCallConvArgs_sysv6]; dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜rb.readReg64 .rdi = key⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hrdi => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded getauxvalAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 67 := hb.1
  have hTgtAuxv : (base + BitVec.ofNat 64 15) + (X86.Obj.word32OfBytesLE slice 11).signExtend 64 =
      libc + 8#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0xb, kind := .pc32, target := .sym "__libc" false, addend := 4 })
      (by simp [getauxvalAtom]) (Or.inl rfl)
      (fun r1 hr1 => by simp [getauxvalAtom] at hr1; rcases hr1 with rfl | rfl | rfl <;> decide)
      hLibcDef 15
    dsimp only at h; refine h.trans ?_
    change libc + 8#64 = _; rfl
  have hTgtSec : (base + BitVec.ofNat 64 42) + (X86.Obj.word32OfBytesLE slice 38).signExtend 64 =
      libc + 2#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x26, kind := .pc32, target := .sym "__libc" false, addend := -2 })
      (by simp [getauxvalAtom]) (Or.inl rfl)
      (fun r1 hr1 => by simp [getauxvalAtom] at hr1; rcases hr1 with rfl | rfl | rfl <;> decide)
      hLibcDef 42
    dsimp only at h; refine h.trans ?_
    change libc + 2#64 = _; rfl
  have hTgtErrno : (base + BitVec.ofNat 64 55) + (X86.Obj.word32OfBytesLE slice 51).signExtend 64 =
      pl.atomAddr errno_locationAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x33, kind := .plt32, target := .sym "___errno_location" false, addend := -4 })
      (by simp [getauxvalAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [getauxvalAtom] at hr1; rcases hr1 with rfl | rfl | rfl <;> decide)
      hErrnoDef 55
    dsimp only at h; refine h.trans ?_
    change pl.symAddr "___errno_location" + 0#64 = _
    rw [BitVec.add_zero, hErrnoAddr]
  obtain ⟨a0, a1, a2, a3, hABs, hAW⟩ := slice_word32_take4 (slice := slice) (off := 11) (by omega)
  obtain ⟨s0, s1, s2, s3, hSBs, hSW⟩ := slice_word32_take4 (slice := slice) (off := 38) (by omega)
  obtain ⟨e0, e1, e2, e3, hEBs, hEW⟩ := slice_word32_take4 (slice := slice) (off := 51) (by omega)
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x41#8, 0x54#8] := by
    have h := codeAt_atom_noReloc_eq hreal (off := 0) (len := 2) (sub := [0x41#8, 0x54#8]) (by decide) (by decide) (by decide)
    rw [BitVec.add_zero] at h; exact h
  have hc2 : X86.codeAt base slice ⊢ X86.codeAt (base + 2#64) [0x48#8, 0x83#8, 0xff#8, 0x17#8] :=
    codeAt_atom_noReloc_eq hreal (off := 2) (len := 4) (by decide) (by decide) (by decide)
  have hc6 : X86.codeAt base slice ⊢ X86.codeAt (base + 6#64) [0x74#8, 0x1a#8] :=
    codeAt_atom_noReloc_eq hreal (off := 6) (len := 2) (by decide) (by decide) (by decide)
  have hc8 : X86.codeAt base slice ⊢ X86.codeAt (base + 8#64) [0x48#8, 0x8b#8, 0x05#8, a0, a1, a2, a3] := by
    have h := codeAt_atom_subslice hreal (off := 8) (len := 7) (by decide)
    have hsplit : (slice.drop 8).take 7 = (slice.drop 8).take 3 ++ (slice.drop 11).take 4 := list_take_split slice 8 3 4
    have hop : (slice.drop 8).take 3 = [0x48#8, 0x8b#8, 0x05#8] := by
      simpa [getauxvalAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 8) (len := 3) (by decide)
    rw [hsplit, hop, hABs] at h; exact h
  have hc15 : X86.codeAt base slice ⊢ X86.codeAt (base + 15#64) [0x4c#8, 0x8b#8, 0x20#8] :=
    codeAt_atom_noReloc_eq hreal (off := 15) (len := 3) (by decide) (by decide) (by decide)
  have hc18 : X86.codeAt base slice ⊢ X86.codeAt (base + 18#64) [0x4d#8, 0x85#8, 0xe4#8] :=
    codeAt_atom_noReloc_eq hreal (off := 18) (len := 3) (by decide) (by decide) (by decide)
  have hc21 : X86.codeAt base slice ⊢ X86.codeAt (base + 21#64) [0x74#8, 0x1b#8] :=
    codeAt_atom_noReloc_eq hreal (off := 21) (len := 2) (by decide) (by decide) (by decide)
  have hc23 : X86.codeAt base slice ⊢ X86.codeAt (base + 23#64) [0x49#8, 0x39#8, 0xfc#8] :=
    codeAt_atom_noReloc_eq hreal (off := 23) (len := 3) (by decide) (by decide) (by decide)
  have hc26 : X86.codeAt base slice ⊢ X86.codeAt (base + 26#64) [0x74#8, 0x10#8] :=
    codeAt_atom_noReloc_eq hreal (off := 26) (len := 2) (by decide) (by decide) (by decide)
  have hc28 : X86.codeAt base slice ⊢ X86.codeAt (base + 28#64) [0x48#8, 0x83#8, 0xc0#8, 0x10#8] :=
    codeAt_atom_noReloc_eq hreal (off := 28) (len := 4) (by decide) (by decide) (by decide)
  have hc32 : X86.codeAt base slice ⊢ X86.codeAt (base + 32#64) [0xeb#8, 0xed#8] :=
    codeAt_atom_noReloc_eq hreal (off := 32) (len := 2) (by decide) (by decide) (by decide)
  have hc34 : X86.codeAt base slice ⊢ X86.codeAt (base + 34#64) [0x4c#8, 0x0f#8, 0xbe#8, 0x25#8, s0, s1, s2, s3] := by
    have h := codeAt_atom_subslice hreal (off := 34) (len := 8) (by decide)
    have hsplit : (slice.drop 34).take 8 = (slice.drop 34).take 4 ++ (slice.drop 38).take 4 := list_take_split slice 34 4 4
    have hop : (slice.drop 34).take 4 = [0x4c#8, 0x0f#8, 0xbe#8, 0x25#8] := by
      simpa [getauxvalAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 34) (len := 4) (by decide)
    rw [hsplit, hop, hSBs] at h; exact h
  have hc42 : X86.codeAt base slice ⊢ X86.codeAt (base + 42#64) [0xeb#8, 0x11#8] :=
    codeAt_atom_noReloc_eq hreal (off := 42) (len := 2) (by decide) (by decide) (by decide)
  have hc44 : X86.codeAt base slice ⊢ X86.codeAt (base + 44#64) [0x4c#8, 0x8b#8, 0x60#8, 0x08#8] :=
    codeAt_atom_noReloc_eq hreal (off := 44) (len := 4) (by decide) (by decide) (by decide)
  have hc48 : X86.codeAt base slice ⊢ X86.codeAt (base + 48#64) [0xeb#8, 0x0b#8] :=
    codeAt_atom_noReloc_eq hreal (off := 48) (len := 2) (by decide) (by decide) (by decide)
  have hc50 : X86.codeAt base slice ⊢ X86.codeAt (base + 50#64) [0xe8#8, e0, e1, e2, e3] := by
    have h := codeAt_atom_subslice hreal (off := 50) (len := 5) (by decide)
    have hsplit : (slice.drop 50).take 5 = (slice.drop 50).take 1 ++ (slice.drop 51).take 4 := list_take_split slice 50 1 4
    have hop : (slice.drop 50).take 1 = [0xe8#8] := by
      simpa [getauxvalAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 50) (len := 1) (by decide)
    rw [hsplit, hop, hEBs] at h; exact h
  have hc55 : X86.codeAt base slice ⊢ X86.codeAt (base + 55#64) [0xc7#8, 0x00#8, 0x02#8, 0x00#8, 0x00#8, 0x00#8] :=
    codeAt_atom_noReloc_eq hreal (off := 55) (len := 6) (by decide) (by decide) (by decide)
  have hc61 : X86.codeAt base slice ⊢ X86.codeAt (base + 61#64) [0x4c#8, 0x89#8, 0xe0#8] :=
    codeAt_atom_noReloc_eq hreal (off := 61) (len := 3) (by decide) (by decide) (by decide)
  have hc64 : X86.codeAt base slice ⊢ X86.codeAt (base + 64#64) [0x41#8, 0x5c#8] :=
    codeAt_atom_noReloc_eq hreal (off := 64) (len := 2) (by decide) (by decide) (by decide)
  have hc66 : X86.codeAt base slice ⊢ X86.codeAt (base + 66#64) [0xc3#8] :=
    codeAt_atom_noReloc_eq hreal (off := 66) (len := 1) (by decide) (by decide) (by decide)
  let rsp1 := rsp - 8#64
  let rsp2 := rsp - 16#64
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap) h264 ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp1 (cap - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8) (by omega) ?_
  have hr2 : rsp1 - 8#64 = rsp2 := bv64_sub_sub_8 rsp 8
  rw [hr2]
  -- 0: push r12
  let rb1 := rb.writeReg64 .rsp rsp1
  refine step_bind hc0 (step_push_reg64 (cfg := cfg) (pc := base) (bs := [0x41#8, 0x54#8]) (src := .r12) (rb := rb)
    (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
  -- 2: cmp rdi, 23
  obtain ⟨rf2, hrf2⟩ : ∃ rf2, rf2 = (computeSub .Q64 key 23#64 false rb.rflags.df).2 := ⟨_, rfl⟩
  let rb2 := rb1.setRFlags rf2
  have hdf2 : rb2.rflags.df = rb.rflags.df := by
    change rf2.df = rb.rflags.df
    rw [hrf2, computeSub_df]
  have hs1 : X86.Reaches cfg (base + 2#64)
      (X86.codeAt (base + 2#64) [0x48#8, 0x83#8, 0xff#8, 0x17#8] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = base + 6#64⌝ ∗ X86.regsOwn rb2) := by
    have h := step_cmp_reg64_imm (cfg := cfg) (pc := base + 2#64) (imm := 23#64)
      (bs := [0x48#8, 0x83#8, 0xff#8, 0x17#8]) (r := .rdi) (rb := rb1)
      (hext _) (by decide) (by decide) (by decide)
    have hr1 : rb1.readReg64 .rdi = key := hrdi
    have hdf1 : rb1.rflags.df = rb.rflags.df := rfl
    rw [hr1, hdf1, ← hrf2] at h; simpa [rb2, bv64_add_ofNat] using h
  refine step_bind hc2 hs1 (by sep_perm) ?_
  -- 6: je 0x22
  by_cases hSec : key = 23#64
  · -- AT_SECURE path
    have hje : evalCond .e rb2.rflags = true := by
      change evalCond .e rf2 = true
      rw [hrf2, evalCond_je_subFlags]; simp [hSec]
    have hs2 : X86.Reaches cfg (base + 6#64)
        (X86.codeAt (base + 6#64) [0x74#8, 0x1a#8] ∗ X86.regsOwn rb2)
        (fun pc' => ⌜pc' = base + 34#64⌝ ∗ X86.regsOwn rb2) := by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 6#64) (disp := 0x1a#64)
        (bs := [0x74#8, 0x1a#8]) (cc := .e) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
      simpa [hje, bv64_add_ofNat] using h
    refine step_bind hc6 hs2 (by sep_perm) ?_
    let rb3 := rb2.writeReg64 .r12 (secureByte.signExtend 64)
    have hs3 : X86.Reaches cfg (base + 34#64)
        (X86.codeAt (base + 34#64) [0x4c#8, 0x0f#8, 0xbe#8, 0x25#8, s0, s1, s2, s3] ∗
          X86.regsOwn rb2 ∗ X86.ptsTo (libc + 2#64) .discarded [secureByte])
        (fun pc' => ⌜pc' = base + 42#64⌝ ∗ X86.regsOwn rb3 ∗ X86.ptsTo (libc + 2#64) .discarded [secureByte]) := by
      have h := step_movsbq_rip (cfg := cfg) (pc := base + 34#64)
        (disp := (X86.Obj.word32OfBytesLE [s0, s1, s2, s3] 0).signExtend 64)
        (bs := [0x4c#8, 0x0f#8, 0xbe#8, 0x25#8, s0, s1, s2, s3]) (dst := .r12) (rb := rb2)
        (q := .discarded) (b := secureByte) (hext _) (by simp) (by simp) (decode_movsbq_r12_rip s0 s1 s2 s3)
      dsimp only [List.length_cons, List.length_nil] at h
      rw [hSW, bv64_add_ofNat, hTgtSec] at h; simpa [rb3] using h
    refine step_bind hc34 hs3 (by sep_perm) ?_
    have hs4 : X86.Reaches cfg (base + 42#64)
        (X86.codeAt (base + 42#64) [0xeb#8, 0x11#8] ∗ X86.regsOwn rb3)
        (fun pc' => ⌜pc' = base + 61#64⌝ ∗ X86.regsOwn rb3) := by
      have h := step_jmp_rel (cfg := cfg) (pc := base + 42#64) (disp := 0x11#64)
        (bs := [0xeb#8, 0x11#8]) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
      simpa [bv64_add_ofNat] using h
    refine step_bind hc42 hs4 (by sep_perm) ?_
    have hEp := getauxval_epilogue (cfg := cfg) (base := base) (slice := slice)
      (rb := rb) (rbE := rb3) (retAddr := retAddr) (retVal := secureByte.signExtend 64) (cap := cap)
      (PostR := X86.ptsTo (libc + 2#64) .discarded [secureByte] ∗ X86.ptsToU64 (libc + 8#64) .discarded auxvPtr ∗
        AuxvMem auxvPtr pairs ∗ ErrnoOwn tp)
      (DropR := CodeAtomLoaded errno_locationAtom pl ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased)
      hext hcap h264 hc61 hc64 hc66 rfl rfl hdf2 rfl rfl rfl rfl rfl
    refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) hEp
    simp only [hSec, ite_true]
    refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rb' => X86.Entails.trans ?_ (X86.sepExists_intro _ rb'))
    sep_perm
  · -- Non-AT_SECURE path: scan `AuxvMem auxvPtr pairs`
    have hje : evalCond .e rb2.rflags = false := by
      change evalCond .e rf2 = false
      rw [hrf2, evalCond_je_subFlags]; simp [hSec]
    have hs2 : X86.Reaches cfg (base + 6#64)
        (X86.codeAt (base + 6#64) [0x74#8, 0x1a#8] ∗ X86.regsOwn rb2)
        (fun pc' => ⌜pc' = base + 8#64⌝ ∗ X86.regsOwn rb2) := by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 6#64) (disp := 0x1a#64)
        (bs := [0x74#8, 0x1a#8]) (cc := .e) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
      simpa [hje, bv64_add_ofNat] using h
    refine step_bind hc6 hs2 (by sep_perm) ?_
    let rb3 := rb2.writeReg64 .rax auxvPtr
    have hs3 : X86.Reaches cfg (base + 8#64)
        (X86.codeAt (base + 8#64) [0x48#8, 0x8b#8, 0x05#8, a0, a1, a2, a3] ∗
          X86.regsOwn rb2 ∗ X86.ptsToU64 (libc + 8#64) .discarded auxvPtr)
        (fun pc' => ⌜pc' = base + 15#64⌝ ∗ X86.regsOwn rb3 ∗ X86.ptsToU64 (libc + 8#64) .discarded auxvPtr) := by
      have h := step_mov_reg64_rip_mem64 (cfg := cfg) (pc := base + 8#64)
        (disp := (X86.Obj.word32OfBytesLE [a0, a1, a2, a3] 0).signExtend 64)
        (bs := [0x48#8, 0x8b#8, 0x05#8, a0, a1, a2, a3]) (dst := .rax) (rb := rb2)
        (q := .discarded) (v := auxvPtr) (hext _) (by simp) (by simp) (decode_mov_rax_rip a0 a1 a2 a3)
      dsimp only [List.length_cons, List.length_nil] at h
      rw [hAW, bv64_add_ofNat, hTgtAuxv] at h; simpa [rb3] using h
    refine step_bind hc8 hs3 (by sep_perm) ?_
    have hRun := getauxval_loop (cfg := cfg) (pl := pl) (base := base) (slice := slice)
      (rb := rb) (retAddr := retAddr) (tp := tp) (libc := libc) (auxvPtr := auxvPtr)
      (key := key) (secureByte := secureByte) (cap := cap)
      (e0 := e0) (e1 := e1) (e2 := e2) (e3 := e3)
      hprog halign hdf hcap hcapRsp h264 hEW hTgtErrno
      hc15 hc18 hc21 hc23 hc26 hc28 hc32 hc44 hc48 hc50 hc55 hc61 hc64 hc66
      pairs auxvPtr rb3 rfl hrdi rfl hdf2 rfl rfl rfl rfl rfl
    refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) hRun
    simp only [hSec, ite_false]
    exact X86.Entails.refl _

end VerifiedLibraries.MuslRustX86

end
