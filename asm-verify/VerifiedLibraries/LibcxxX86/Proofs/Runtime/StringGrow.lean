/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
public import VerifiedLibraries.LibcxxX86.Generated.LibcxxX86Atoms
public import VerifiedLibraries.LibcxxX86.Proofs.Containers.StringAt
public import VerifiedLibraries.LibcxxX86.Proofs.Runtime.StringFrame
public import VerifiedLibraries.LibcxxX86.Proofs.Runtime.StringCore

import ProofLib.X86.Sep.Tactics
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.CxxAbiX86.Proofs.StepHelpers
import VerifiedLibraries.LibcxxX86.Proofs.StepHelpers
import VerifiedLibraries.LibcxxX86.Proofs.SeqHelpers
import VerifiedLibraries.LibcxxX86.Proofs.Runtime.KSteps
import VerifiedLibraries.LibcxxX86.Proofs.Runtime.StringSteps
import VerifiedLibraries.LibcxxX86.Proofs.Runtime.StringGrowSteps

set_option autoImplicit false
set_option maxRecDepth 4096

/-!
# LLVM `libc++` `basic_string<char>::__grow_by_and_replace` Proof (`StringGrow`)

SysV x86-64 machine-code proof for `std_1_basic_string_grow_by_and_replaceAtom`
(`_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc`),
including its 2 stack-passed arguments (`n_add` at `rsp+8`, `p_new_stuff` at `rsp+16`) and
a direct `call_rel32_grow_by_and_replace` helper for callers such as `append(const char*, size_t)`.
-/

public section

namespace VerifiedLibraries.LibcxxX86

open AtomSep (Dfrac)
open X86 X86.Obj X86.ObjLink X86.Process
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.CxxAbiX86.Helpers
open VerifiedLibraries.LibcxxX86.Helpers
open scoped X86.SepNotation

/-! ## 1. Growth Capacity & Public Contract -/

/-- Allocation byte capacity chosen by `basic_string<char>::__grow_by_and_replace`. -/
@[expose] def growByAndReplaceCap (curCap reqCap : Nat) : Nat :=
  alignAllocSize (max reqCap (2 * curCap))

theorem growByAndReplaceCap_eq {curCap reqCap : Nat} (hcur : 22 ≤ curCap) :
    growByAndReplaceCap curCap reqCap = (max reqCap (2 * curCap) / 8 + 1) * 8 := by
  unfold growByAndReplaceCap alignAllocSize Libcxx.Pure.alignUp8; split <;> omega

theorem growByAndReplaceCap_even (curCap reqCap : Nat) : growByAndReplaceCap curCap reqCap % 2 = 0 := by
  unfold growByAndReplaceCap alignAllocSize Libcxx.Pure.alignUp8; split <;> omega

theorem growByAndReplaceCap_ge_24 {curCap reqCap : Nat} (hcur : 22 ≤ curCap) :
    24 ≤ growByAndReplaceCap curCap reqCap := by
  rw [growByAndReplaceCap_eq hcur]; omega

theorem growByAndReplaceCap_gt_req (curCap reqCap : Nat) :
    reqCap < growByAndReplaceCap curCap reqCap := by
  unfold growByAndReplaceCap alignAllocSize Libcxx.Pure.alignUp8; split <;> omega

/-- 8-argument SysV x86-64 contract for `__grow_by_and_replace` (6 register args + 2 stack args
    `n_add` at `rsp + 8` and `p_new_stuff` at `rsp + 16`). -/
@[expose] def LibcxxGrowByAndReplaceOk (cfg : RunCfg) (addr : BitVec 64) (ctx : X86.SepProp)
    (heapPre heapPost : X86.SepProp) (block : BitVec 64 → Nat → X86.SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8))
    (oldCapArg deltaCap nCopy nDel : Nat) (pNew : BitVec 64) (qNew : Dfrac) (newBytes : List (BitVec 8))
    (stackNeed : Nat) : Prop :=
  ∀ (rb : X86Regs) (retAddr : BitVec 64) (cap : Nat),
    X86.rspAlignedEntry (rb.readReg64 .rsp) → rb.rflags.df = false → stackNeed ≤ cap →
    rb.readReg64 .rdi = strPtr →
    rb.readReg64 .rsi = BitVec.ofNat 64 oldCapArg →
    rb.readReg64 .rdx = BitVec.ofNat 64 deltaCap →
    rb.readReg64 .rcx = BitVec.ofNat 64 bs.length →
    rb.readReg64 .r8 = BitVec.ofNat 64 nCopy →
    rb.readReg64 .r9 = BitVec.ofNat 64 nDel →
    oldCapArg + deltaCap ≤ 0x7ffffffffffffff3 →
    nCopy + nDel ≤ bs.length →
    bs.length - nDel + newBytes.length ≤ oldCapArg + deltaCap →
    X86.Reaches cfg addr
      (ctx ∗ X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
        LibcxxStringAt block strPtr bs ∗ X86.ptsTo pNew qNew newBytes ∗ heapPre)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb',
        ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
        LibcxxStringAt block strPtr (bs.take nCopy ++ newBytes ++ bs.drop (nCopy + nDel)) ∗
        X86.ptsTo pNew qNew newBytes ∗ heapPost)

/-- Execute a 5-byte `call rel32` to `__grow_by_and_replace` with stack args already at `rsp` and `rsp + 8`. -/
theorem call_rel32_grow_by_and_replace {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement}
    {ctx heapPre heapPost : X86.SepProp} [X86.SepPersistent ctx] {slice : List (BitVec 8)}
    {off oldCapArg deltaCap nCopy nDel stackNeed cap : Nat} {sym : String} {weak : Bool}
    {block : BitVec 64 → Nat → X86.SepProp} {strPtr pNew : BitVec 64} {qNew : Dfrac}
    {bs newBytes : List (BitVec 8)} {rb : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hnoOp : sliceHasNoReloc atom.relocs off 1 = true) (hbyteOp : (atom.bytes.drop off).take 1 = [0xe8#8])
    (hoff : off + 5 ≤ atom.bytes.length)
    (hr : { offset := off + 1, kind := .plt32, target := .sym sym weak, addend := -4 } ∈ atom.relocs)
    (hnotTls : notTlsPaired atom.relocs { offset := off + 1, kind := .plt32, target := .sym sym weak, addend := -4 })
    (hdef : pl.isUndefWeakTarget (.sym sym weak) = false)
    (halign : X86.rspAligned16 (rb.readReg64 .rsp)) (hrsp8 : 8 ≤ (rb.readReg64 .rsp).toNat)
    (hdf : rb.rflags.df = false) (hcap : stackNeed + 8 ≤ cap)
    (hrdi : rb.readReg64 .rdi = strPtr) (hrsi : rb.readReg64 .rsi = BitVec.ofNat 64 oldCapArg)
    (hrdx : rb.readReg64 .rdx = BitVec.ofNat 64 deltaCap) (hrcx : rb.readReg64 .rcx = BitVec.ofNat 64 bs.length)
    (hr8 : rb.readReg64 .r8 = BitVec.ofNat 64 nCopy) (hr9 : rb.readReg64 .r9 = BitVec.ofNat 64 nDel)
    (hreq : oldCapArg + deltaCap ≤ 0x7ffffffffffffff3) (hnd : nCopy + nDel ≤ bs.length)
    (hnewLen : bs.length - nDel + newBytes.length ≤ oldCapArg + deltaCap)
    (hcallee : LibcxxGrowByAndReplaceOk cfg (pl.symAddr sym) ctx heapPre heapPost block strPtr bs
      oldCapArg deltaCap nCopy nDel pNew qNew newBytes stackNeed)
    (hk : ∀ rb' : X86Regs,
      rb'.readReg64 .rsp = rb.readReg64 .rsp → rb'.rflags.df = false →
      rb'.readReg64 .rbx = rb.readReg64 .rbx → rb'.readReg64 .rbp = rb.readReg64 .rbp →
      rb'.readReg64 .r12 = rb.readReg64 .r12 → rb'.readReg64 .r13 = rb.readReg64 .r13 →
      rb'.readReg64 .r14 = rb.readReg64 .r14 → rb'.readReg64 .r15 = rb.readReg64 .r15 →
      X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 5))
        (X86.codeAt (pl.atomAddr atom.id) slice ∗ ctx ∗ X86.regsOwn rb' ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsToU64 (rb.readReg64 .rsp) .full (BitVec.ofNat 64 newBytes.length) ∗
          X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full pNew ∗
          LibcxxStringAt block strPtr (bs.take nCopy ++ newBytes ++ bs.drop (nCopy + nDel)) ∗
          X86.ptsTo pNew qNew newBytes ∗ heapPost ∗ F) post) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ ctx ∗ X86.regsOwn rb ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 (rb.readReg64 .rsp) .full (BitVec.ofNat 64 newBytes.length) ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full pNew ∗
        LibcxxStringAt block strPtr bs ∗ X86.ptsTo pNew qNew newBytes ∗ heapPre ∗ F) post := by
  obtain ⟨b0, b1, b2, b3, hc, htgt⟩ := extract_plt32_5_any hreal hnoOp hbyteOp hoff hr hnotTls hdef
  have h8 : 8 ≤ cap := by omega
  have hlen := X86.extract_pers (X86.stackBytes_length_le (rb.readReg64 .rsp) cap)
  refine X86.Reaches.mono_pre
    (X86.Entails.trans (by sep_perm : _ ⊢ X86.stackBytes (rb.readReg64 .rsp) cap ∗ _)
      (X86.Entails.trans (X86.sepConj_mono_left _ hlen) (by sep_perm : _ ⊢ ⌜cap ≤ 2 ^ 64⌝ ∗ _)))
    (X86.Reaches.pure_left fun h264 => ?_)
  have hSplit := X86.retSlot_push_split (rsp := rb.readReg64 .rsp) h8
  have hst := X86.step_call_rel (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64) (bs := [0xe8#8, b0, b1, b2, b3])
    (rb := rb) (hext _) (by simp) (by simp) (decode_callRel_5 b0 b1 b2 b3)
  have hdupC : X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) [0xe8#8, b0, b1, b2, b3] :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _)) (X86.sepConj_mono_right _ hc)
  have hdupCtx : ctx ⊢ ctx ∗ ctx := X86.Entails.of_eq (X86.pers_dup ctx)
  refine X86.Reaches.trans
    (X86.Reaches.mono_pre
      (X86.Entails.trans (by sep_perm :
          _ ⊢ X86.stackBytes (rb.readReg64 .rsp) cap ∗ X86.codeAt (pl.atomAddr atom.id) slice ∗ ctx ∗ _)
        (X86.Entails.trans (X86.sepConj_mono hSplit (X86.sepConj_mono hdupC (X86.sepConj_mono hdupCtx X86.Entails.rfl))) (by sep_perm)))
      (X86.Reaches.frame _ hst)) fun pc0 => ?_
  rw [X86.sepConj_assoc]; refine X86.reaches_pure_elim fun hpc0 => ?_
  have hlen5 : BitVec.ofNat 64 ([0xe8#8, b0, b1, b2, b3] : List (BitVec 8)).length = 5#64 := rfl
  rw [hpc0, hlen5, htgt]
  let rbE := rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)
  have hspE : rbE.readReg64 .rsp = rb.readReg64 .rsp - 8#64 := readReg64_writeReg64_eq _ _ _
  have ha0 : rbE.readReg64 .rsp + 8#64 = rb.readReg64 .rsp := by rw [hspE]; bv_omega
  have ha1 : rbE.readReg64 .rsp + 16#64 = rb.readReg64 .rsp + 8#64 := by rw [hspE]; bv_omega
  have hrun := hcallee rbE (pl.atomAddr atom.id + BitVec.ofNat 64 off + 5#64) (cap - 8)
    (by rw [hspE]; exact X86.rspAligned16_sub8_entry halign hrsp8) (by dsimp only [rbE]; rw [rflags_writeReg64, hdf])
    (by omega)
    (by dsimp only [rbE]; rw [readReg64_writeReg64_ne _ (by decide), hrdi])
    (by dsimp only [rbE]; rw [readReg64_writeReg64_ne _ (by decide), hrsi])
    (by dsimp only [rbE]; rw [readReg64_writeReg64_ne _ (by decide), hrdx])
    (by dsimp only [rbE]; rw [readReg64_writeReg64_ne _ (by decide), hrcx])
    (by dsimp only [rbE]; rw [readReg64_writeReg64_ne _ (by decide), hr8])
    (by dsimp only [rbE]; rw [readReg64_writeReg64_ne _ (by decide), hr9]) hreq hnd hnewLen
  rw [ha0, ha1, hspE] at hrun
  refine X86.Reaches.trans
    (X86.Reaches.mono_pre (by unfold X86.retSlot; dsimp only [rbE]; sep_perm) (X86.Reaches.frame _ hrun)) fun pc1 => ?_
  rw [X86.sepConj_assoc]; refine X86.reaches_pure_elim fun hpc1 => ?_
  rw [hpc1, bv64_add_ofNat, X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb' => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜SysvPreserved sysv6Cc rbE rb'⌝ ∗ _)
    (X86.reaches_pure_elim fun hpres => ?_)
  have hrsp' : rb'.readReg64 .rsp = rb.readReg64 .rsp := by
    have h1 := hpres.rsp_eq; rw [hspE, BitVec.sub_add_cancel] at h1; exact h1
  have hdf' : rb'.rflags.df = false := hpres.2.1.trans (by dsimp only [rbE]; rw [rflags_writeReg64, hdf])
  have hcs : ∀ (r : Reg64), X86Loc.gpr r ∈ sysv6Cc.preservedLocs → r ≠ .rsp → rb'.readReg64 r = rb.readReg64 r := fun r hloc hne => by
    have hval := hpres.2.2 (.gpr r) hloc
    simp only [x86LocEnv] at hval; injection hval with _ heq
    exact heq.trans (readReg64_writeReg64_ne rb hne.symm _)
  have hrejoin : (X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
      X86.retSlot (rb.readReg64 .rsp - 8#64) (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 5))) ⊢
      |==> X86.stackBytes (rb.readReg64 .rsp) cap := X86.retSlot_pop_join h8 h264
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm) (X86.sepConj_mono_left _ hrejoin)) ?_
  refine X86.reaches_bupd (X86.Entails.trans (X86.bupd_frame_r _ _) X86.Entails.rfl) ?_
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.codeAt (pl.atomAddr atom.id) slice ∗ ctx ∗ X86.regsOwn rb' ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 (rb.readReg64 .rsp) .full (BitVec.ofNat 64 newBytes.length) ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full pNew ∗
        LibcxxStringAt block strPtr (bs.take nCopy ++ newBytes ++ bs.drop (nCopy + nDel)) ∗
        X86.ptsTo pNew qNew newBytes ∗ heapPost ∗ F) ∗ _) (X86.sepConj_elim_left _ _))
    (hk rb' hrsp' hdf'
      (hcs .rbx (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]) (by decide))
      (hcs .rbp (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]) (by decide))
      (hcs .r12 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]) (by decide))
      (hcs .r13 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]) (by decide))
      (hcs .r14 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]) (by decide))
      (hcs .r15 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]) (by decide)))

/-! ## 2. Local Compact Macros & List Splitting -/

private abbrev gAtom := std_1_basic_string_grow_by_and_replaceAtom

local macro "g_mov" off:term "," bs:term "," dst:term "," src:term "," vs:term "," h:term : tactic =>
  `(tactic| refine k_mov_rr (atom := gAtom) (off := $off) (bs := $bs) (dst := $dst) (src := $src) (vs := $vs)
    (by assumption) (by assumption) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) $h ?_)

local macro "g_lea" off:term "," bs:term "," dst:term "," baseR:term "," disp:term "," vb:term "," h:term : tactic =>
  `(tactic| refine k_lea_r64_disp (atom := gAtom) (off := $off) (bs := $bs) (dst := $dst) (baseR := $baseR)
    (disp := $disp) (vb := $vb) (by assumption) (by assumption) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) $h ?_)

local macro "g_jt" off:term "," tgt:term "," bs:term "," cc:term "," disp:term "," hc:term : tactic =>
  `(tactic| refine k_jcc_t (atom := gAtom) (off := $off) (target := $tgt) (bs := $bs) (cc := $cc) (disp := $disp)
    (by assumption) (by assumption) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) $hc (by decide) ?_)

local macro "g_jf" off:term "," bs:term "," cc:term "," disp:term "," hc:term : tactic =>
  `(tactic| refine k_jcc_f (atom := gAtom) (off := $off) (bs := $bs) (cc := $cc) (disp := $disp)
    (by assumption) (by assumption) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) $hc ?_)

local macro "g_cmov" off:term "," bs:term "," cc:term "," dst:term "," src:term "," vs:term "," c:term "," hc:term "," hs:term : tactic =>
  `(tactic| refine k_cmov_rr (atom := gAtom) (off := $off) (bs := $bs) (cc := $cc) (dst := $dst) (src := $src)
    (vs := $vs) (c := $c) (by assumption) (by assumption) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) $hc $hs ?_)

private theorem readReg8_lo_eq {rb : X86Regs} {r8 : Reg8} (r : Reg64) {v : BitVec 64}
    (hlo : r8.isHigh = false) (hr : r8.toReg64 = r) (hv : rb.readReg64 r = v) :
    rb.readReg8 r8 = v.truncate 8 := by
  have h1 : rb.regs.get r = v := hv
  simp only [X86Regs.readReg8, hlo, hr, h1, Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb', BitVec.truncate]

private theorem list_split3 {α : Type} (l : List α) {a b : Nat} :
    l = l.take a ++ (l.drop a).take b ++ l.drop (a + b) := by
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

private theorem bv64_add_neg1 {n : Nat} (hpos : 1 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n + 0xffffffffffffffff#64 = BitVec.ofNat 64 (n - 1) := by
  have h1 : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have h2 : (BitVec.ofNat 64 (n - 1)).toNat = n - 1 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (0xffffffffffffffff#64).toNat = 2 ^ 64 - 1 := rfl
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, h1, h2, hc]; omega

private theorem bv64_sub_ofNat {a b : Nat} (hle : b ≤ a) (hlt : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have ha : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hb : (BitVec.ofNat 64 b).toNat = b := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hle' : BitVec.ofNat 64 b ≤ BitVec.ofNat 64 a := by rw [BitVec.le_def, ha, hb]; exact hle
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le hle', ha, hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem k_add_rr_ext {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {dst src : Reg64} {vd vs : BitVec 64} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .add .Q64 (.reg dst) (.reg src), bs.length))
    (hd : rb.readReg64 dst = vd) (hs : rb.readReg64 src = vs)
    (hk : ∀ rb1 : X86Regs, rb1.regs = (rb.writeReg64 dst (vd + vs)).regs → rb1.rflags.df = rb.rflags.df →
      X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
        (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb1 ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q :=
  k_add_rr hext hreal hno hoff hbs hpos hle15 hdec hd hs (hk _ rfl (computeAdd_df _ _ _ _ _))

private theorem g_grow_cap_4f {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {rb : X86Regs} {curCap reqCap : Nat} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice gAtom pl slice = true)
    (hcur : curCap ≤ 0x7ffffffffffffff3) (hreq : reqCap ≤ 0x7ffffffffffffff3)
    (hrcx : rb.readReg64 .rcx = BitVec.ofNat 64 curCap)
    (hrsi : rb.readReg64 .rsi = BitVec.ofNat 64 reqCap)
    (hk : ∀ rb', rb'.readReg64 .rbp = BitVec.ofNat 64 (growByAndReplaceCap curCap reqCap) →
      (∀ r, r ≠ .rcx → r ≠ .rax → r ≠ .rdx → r ≠ .rbp → rb'.readReg64 r = rb.readReg64 r) →
      rb'.rflags.df = rb.rflags.df →
      X86.Reaches cfg (pl.atomAddr gAtom.id + 0x87#64) (X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rb' ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr gAtom.id + 0x4f#64) (X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  refine k_grow_cap (atom := gAtom) (off := 0x4f) (curR := .rcx) (tmpR := .rax) (reqR := .rsi) (limR := .rdx) (dstR := .rbp)
    (b0 := [0x48#8, 0x8d#8, 0x04#8, 0x09#8]) (b1 := [0x48#8, 0x39#8, 0xc6#8])
    (b2 := [0x48#8, 0x0f#8, 0x47#8, 0xc6#8]) (b3 := [0x48#8, 0x83#8, 0xe0#8, 0xf8#8])
    (b4 := [0x48#8, 0x83#8, 0xc0#8, 0x08#8])
    (b5 := [0x48#8, 0xba#8, 0xf3#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0x7f#8])
    (b6 := [0x48#8, 0x39#8, 0xd1#8]) (b7 := [0x48#8, 0xc7#8, 0xc1#8, 0xf8#8, 0xff#8, 0xff#8, 0xff#8])
    (b8 := [0x48#8, 0x0f#8, 0x46#8, 0xc8#8]) (b9 := [0x48#8, 0x83#8, 0xf9#8, 0x18#8])
    (b10 := [0xbd#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8]) (b11 := [0x48#8, 0x0f#8, 0x45#8, 0xe9#8])
    (curCap := curCap) (req := reqCap)
    (by decide) (by decide) (by decide) (by decide) (by decide) hcur (by omega)
    hext hreal (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hrcx hrsi fun rb' hrbp hreg hdf => hk rb' hrbp hreg hdf

/-! ## 3. Tail (`0x104..ret`), Suffix (`0xd4..0x104`), & Prefix+Insert (`0x8f..0xd4`) -/

private theorem g_finish_104 {cfg : RunCfg} {pl : LinkPlacement} {ctx heapMid heapPost : X86.SepProp}
    [X86.SepPersistent ctx] {block : BitVec 64 → Nat → X86.SepProp}
    {strPtr newPtr oldData pNew retAddr w0 w2 : BitVec 64} {qNew : Dfrac}
    {bs newBytes : List (BitVec 8)} {nCopy nDel oldCap newCap delStack cap : Nat}
    {rb rb104 : X86Regs} {slice : List (BitVec 8)} {isLong : Bool}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice gAtom pl slice = true)
    (hdefDel : pl.isUndefWeakTarget (.sym "_ZdlPvm" false) = false) (hSsoGrow : heapMid ⊢ heapPost)
    (hnd : nCopy + nDel ≤ bs.length)
    (hNewCapEven : newCap % 2 = 0) (hNewCapGe24 : 24 ≤ newCap)
    (hNewCapGt : bs.length - nDel + newBytes.length < newCap) (hNewNe : newPtr ≠ 0#64)
    (hNewVa : newPtr.toNat + newCap ≤ X86.X86_USER_VA_LIMIT.toNat)
    (hdf : rb.rflags.df = false) (hcap : 96 + delStack ≤ cap)
    (hAl : X86.rspAligned16 (rb.readReg64 .rsp - 88#64)) (hGe8 : 8 ≤ (rb.readReg64 .rsp - 88#64).toNat)
    (h264 : cap ≤ 2 ^ 64)
    (hdel : ∀ oldPtr oc, 24 ≤ oc → oc % 2 = 0 →
      FnSpecAt cfg (pl.symAddr "_ZdlPvm") ctx (cxxDeleteBlockSpec heapMid heapPost block oldPtr oc delStack))
    (hInv : if isLong then 24 ≤ oldCap ∧ oldCap % 2 = 0 ∧ w0 = (BitVec.ofNat 64 oldCap ||| 1#64) ∧ w2 = oldData ∧ oldData ≠ 0#64
      else w0.truncate 8 = BitVec.ofNat 8 (bs.length * 2) ∧ bs.length ≤ 22)
    (hsp : rb104.readReg64 .rsp = rb.readReg64 .rsp - 88#64) (hdf104 : rb104.rflags.df = false)
    (hrbx : rb104.readReg64 .rbx = strPtr) (hrbp : rb104.readReg64 .rbp = BitVec.ofNat 64 newCap)
    (hr12 : rb104.readReg64 .r12 = BitVec.ofNat 64 nCopy) (hr14 : rb104.readReg64 .r14 = BitVec.ofNat 64 newBytes.length)
    (hr15 : rb104.readReg64 .r15 = newPtr) (hrdx : rb104.readReg64 .rdx = BitVec.ofNat 64 (bs.length - (nCopy + nDel))) :
    let out := bs.take nCopy ++ newBytes ++ bs.drop (nCopy + nDel)
    X86.Reaches cfg (pl.atomAddr gAtom.id + 0x104#64)
      (X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rb104 ∗
        X86.ptsToUninit strPtr 24 ∗
        (if isLong then X86.ptsToUninit oldData oldCap ∗ block oldData oldCap else X86.emp) ∗
        X86.ptsTo newPtr .full out ∗
        X86.ptsToUninit (newPtr + BitVec.ofNat 64 out.length) (newCap - out.length) ∗
        block newPtr newCap ∗ heapMid ∗ X86.ptsTo pNew qNew newBytes ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64) .full w2 ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 8#64) .full (w0 &&& 0xfffffffffffffffe#64) ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 16#64) .full w0 ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 24#64) .full (BitVec.ofNat 64 nDel) ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 32#64) .full (BitVec.ofNat 64 bs.length) ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
        Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 88#64) (cap - 88) ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ ctx)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb',
        ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
        LibcxxStringAt block strPtr out ∗ X86.ptsTo pNew qNew newBytes ∗ heapPost) := by
  intro out
  have houtLen : out.length = newBytes.length + nCopy + (bs.length - (nCopy + nDel)) := by
    simp only [out, List.length_append, List.length_take, List.length_drop]; omega
  refine k_add_rr (atom := gAtom) (off := 0x104) (bs := [0x4d#8, 0x01#8, 0xe6#8]) (dst := .r14) (src := .r12)
    (vd := BitVec.ofNat 64 newBytes.length) (vs := BitVec.ofNat 64 nCopy)
    hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hr14 hr12 ?_
  rw [← BitVec.ofNat_add]
  refine k_add_rr (atom := gAtom) (off := 0x107) (bs := [0x49#8, 0x01#8, 0xd6#8]) (dst := .r14) (src := .rdx)
    (vd := BitVec.ofNat 64 (newBytes.length + nCopy)) (vs := BitVec.ofNat 64 (bs.length - (nCopy + nDel)))
    hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by rw [readReg64_mk_flags, readReg64_writeReg64_eq])
    (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdx]) ?_
  rw [← BitVec.ofNat_add, ← houtLen]
  let rb10a : X86Regs :=
    { ({ rb104.writeReg64 .r14 (BitVec.ofNat 64 (newBytes.length + nCopy)) with
        rflags := (computeAdd .Q64 (BitVec.ofNat 64 newBytes.length) (BitVec.ofNat 64 nCopy) false rb104.rflags.df).2 }).writeReg64
        .r14 (BitVec.ofNat 64 out.length) with
      rflags := (computeAdd .Q64 (BitVec.ofNat 64 (newBytes.length + nCopy))
        (BitVec.ofNat 64 (bs.length - (nCopy + nDel))) false
        (computeAdd .Q64 (BitVec.ofNat 64 newBytes.length) (BitVec.ofNat 64 nCopy) false rb104.rflags.df).2.df).2 }
  have hTail : newCap - out.length = 1 + (newCap - (out.length + 1)) := by omega
  have hlim : X86.X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl
  have ha1 : newPtr + BitVec.ofNat 64 out.length + 1#64 = newPtr + BitVec.ofNat 64 (out.length + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hTail, X86.ptsToUninit_add (by omega), ha1]
  have ha0 : newPtr + BitVec.ofNat 64 out.length + 0#64 = newPtr + BitVec.ofNat 64 out.length := BitVec.add_zero _
  have hsp10a : rb10a.readReg64 .rsp = rb.readReg64 .rsp - 88#64 := by
    dsimp only [rb10a]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags,
      readReg64_writeReg64_ne _ (by decide), hsp]
  have hdf10a : rb10a.rflags.df = false := by dsimp only [rb10a]; simp [computeAdd_df, hdf104]
  have hrbx10a : rb10a.readReg64 .rbx = strPtr := by
    dsimp only [rb10a]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags,
      readReg64_writeReg64_ne _ (by decide), hrbx]
  have hrbp10a : rb10a.readReg64 .rbp = BitVec.ofNat 64 newCap := by
    dsimp only [rb10a]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags,
      readReg64_writeReg64_ne _ (by decide), hrbp]
  have hr14_10a : rb10a.readReg64 .r14 = BitVec.ofNat 64 out.length := by
    dsimp only [rb10a]; rw [readReg64_mk_flags, readReg64_writeReg64_eq]
  have hr15_10a : rb10a.readReg64 .r15 = newPtr := by
    dsimp only [rb10a]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags,
      readReg64_writeReg64_ne _ (by decide), hr15]
  refine X86.Reaches.mono_pre (by rw [ha0]; sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rb10a ∗
        X86.ptsToUninit (newPtr + BitVec.ofNat 64 out.length + 0#64) 1 ∗ _)
    (k_store_u8_sib1_uninit_imm (atom := gAtom) (off := 0x10a) (bs := [0x43#8, 0xc6#8, 0x04#8, 0x37#8, 0x00#8])
      (baseR := .r15) (idxR := .r14) (disp := 0#64) (imm := 0#64) (vb := newPtr) (vi := BitVec.ofNat 64 out.length)
      (rb := rb10a) hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      hr15_10a hr14_10a ?_)
  rw [ha0]
  refine X86.Reaches.mono_pre (by rw [ptsToU64_split_byte0 (rb.readReg64 .rsp - 88#64 + 16#64) .full w0]; sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rb10a ∗
        X86.ptsToU8 (rb.readReg64 .rsp - 88#64 + 16#64) .full (w0.truncate 8) ∗ _)
    (k_test_m8_imm (atom := gAtom) (off := 0x10f) (bs := [0xf6#8, 0x44#8, 0x24#8, 0x10#8, 0x01#8])
      (baseR := .rsp) (disp := 16#64) (imm := 1#64) (vb := rb.readReg64 .rsp - 88#64) (b := w0.truncate 8)
      (rb := rb10a) (q := .full) hext hreal (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide) hsp10a fun rb114 hregs114 he114 _ hdf114 => ?_)
  refine X86.Reaches.mono_pre (by rw [ptsToU64_split_byte0 (rb.readReg64 .rsp - 88#64 + 16#64) .full w0]; sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rb114 ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 16#64) .full w0 ∗ _) ?_
  suffices h124 : ∀ rb124 : X86Regs,
      rb124.readReg64 .rsp = rb.readReg64 .rsp - 88#64 → rb124.rflags.df = false →
      rb124.readReg64 .rbx = strPtr → rb124.readReg64 .rbp = BitVec.ofNat 64 newCap →
      rb124.readReg64 .r14 = BitVec.ofNat 64 out.length → rb124.readReg64 .r15 = newPtr →
      X86.Reaches cfg (pl.atomAddr gAtom.id + 0x124#64)
        (X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rb124 ∗ X86.ptsToUninit strPtr 24 ∗
          X86.ptsTo newPtr .full out ∗ X86.ptsToU8 (newPtr + BitVec.ofNat 64 out.length) .full 0#8 ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 (out.length + 1)) (newCap - (out.length + 1)) ∗
          block newPtr newCap ∗ heapPost ∗ X86.ptsTo pNew qNew newBytes ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64) .full w2 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 8#64) .full (w0 &&& 0xfffffffffffffffe#64) ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 16#64) .full w0 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 24#64) .full (BitVec.ofNat 64 nDel) ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 32#64) .full (BitVec.ofNat 64 bs.length) ∗
          X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
          X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
          Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 88#64) (cap - 88) ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ ctx)
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb',
          ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
          X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
          LibcxxStringAt block strPtr out ∗ X86.ptsTo pNew qNew newBytes ∗ heapPost) by
    cases isLong
    · rcases hInv with ⟨hw0, _⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      g_jt 0x114, 0x124, [0x74#8, 0x0e#8], .e, 0x0e#64,
        (by rw [he114, hw0, show BitVec.truncate 8 1#64 = 1#8 from rfl, sso_tag_byte_lsb]; rfl)
      refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rb114 ∗ X86.ptsToUninit strPtr 24 ∗
            X86.ptsTo newPtr .full out ∗ X86.ptsToU8 (newPtr + BitVec.ofNat 64 out.length) .full 0#8 ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 (out.length + 1)) (newCap - (out.length + 1)) ∗
            block newPtr newCap ∗ heapMid ∗ X86.ptsTo pNew qNew newBytes ∗
            X86.ptsToU64 (rb.readReg64 .rsp - 88#64) .full w2 ∗
            X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 8#64) .full (w0 &&& 0xfffffffffffffffe#64) ∗
            X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 16#64) .full w0 ∗
            X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 24#64) .full (BitVec.ofNat 64 nDel) ∗
            X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 32#64) .full (BitVec.ofNat 64 bs.length) ∗
            X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
            X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
            Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 88#64) (cap - 88) ∗
            X86.retSlot (rb.readReg64 .rsp) retAddr ∗ ctx) ∗ _)
          (X86.Entails.trans (X86.sepConj_elim_left _ _)
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
              (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hSsoGrow))))))))))
        (h124 rb114 (by rw [readReg64_of_regs_eq hregs114, hsp10a]) (hdf114.trans hdf10a)
          (by rw [readReg64_of_regs_eq hregs114, hrbx10a]) (by rw [readReg64_of_regs_eq hregs114, hrbp10a])
          (by rw [readReg64_of_regs_eq hregs114, hr14_10a]) (by rw [readReg64_of_regs_eq hregs114, hr15_10a]))
    · rcases hInv with ⟨h24, heven, hw0, hw2, hdne⟩
      simp only [↓reduceIte]
      g_jf 0x114, [0x74#8, 0x0e#8], .e, 0x0e#64,
        (by rw [he114, hw0, show BitVec.truncate 8 1#64 = 1#8 from rfl, long_capWord_byte0_lsb]; rfl)
      have hmask : (w0 &&& 0xfffffffffffffffe#64) = BitVec.ofNat 64 oldCap := by rw [hw0, long_capWord_mask heven]
      refine X86.Reaches.mono_pre (by sep_perm :
          _ ⊢ X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rb114 ∗
            X86.ptsToU64 (rb.readReg64 .rsp - 88#64) .full w2 ∗ _)
        (k_mov_rm64_0 (atom := gAtom) (off := 0x116) (bs := [0x48#8, 0x8b#8, 0x3c#8, 0x24#8]) (dst := .rdi) (baseR := .rsp)
          (vb := rb.readReg64 .rsp - 88#64) (v := w2) (rb := rb114) (q := .full) hext hreal (by decide)
          (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
          (by rw [readReg64_of_regs_eq hregs114, hsp10a]) ?_)
      let rb11a := rb114.writeReg64 .rdi w2
      refine X86.Reaches.mono_pre (by sep_perm :
          _ ⊢ X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rb11a ∗
            X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 8#64) .full (w0 &&& 0xfffffffffffffffe#64) ∗ _)
        (k_mov_rm64 (atom := gAtom) (off := 0x11a) (bs := [0x48#8, 0x8b#8, 0x74#8, 0x24#8, 0x08#8]) (dst := .rsi) (baseR := .rsp)
          (disp := 8#64) (vb := rb.readReg64 .rsp - 88#64) (v := w0 &&& 0xfffffffffffffffe#64) (rb := rb11a) (q := .full)
          hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
          (by dsimp only [rb11a]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregs114, hsp10a]) ?_)
      let rb11f := rb11a.writeReg64 .rsi (w0 &&& 0xfffffffffffffffe#64)
      have hsp11f : rb11f.readReg64 .rsp = rb.readReg64 .rsp - 88#64 := by
        dsimp only [rb11f, rb11a]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
          readReg64_of_regs_eq hregs114, hsp10a]
      have hdf11f : rb11f.rflags.df = false := by dsimp only [rb11f, rb11a]; rw [rflags_writeReg64, rflags_writeReg64, hdf114, hdf10a]
      refine X86.Reaches.mono_pre ?_
        (call_rel32_any (atom := gAtom) (off := 0x11f) (sym := "_ZdlPvm") (weak := false)
          (calleeSpec := cxxDeleteBlockSpec heapMid heapPost block oldData oldCap delStack) (rb := rb11f) (cap := cap - 88)
          (F := X86.ptsToUninit strPtr 24 ∗ X86.ptsTo newPtr .full out ∗
            X86.ptsToU8 (newPtr + BitVec.ofNat 64 out.length) .full 0#8 ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 (out.length + 1)) (newCap - (out.length + 1)) ∗
            block newPtr newCap ∗ X86.ptsTo pNew qNew newBytes ∗
            X86.ptsToU64 (rb.readReg64 .rsp - 88#64) .full w2 ∗
            X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 8#64) .full (w0 &&& 0xfffffffffffffffe#64) ∗
            X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 16#64) .full w0 ∗
            X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 24#64) .full (BitVec.ofNat 64 nDel) ∗
            X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 32#64) .full (BitVec.ofNat 64 bs.length) ∗
            X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
            X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
            Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.retSlot (rb.readReg64 .rsp) retAddr)
          hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) hdefDel rfl rfl rfl
          (by rw [hsp11f]; exact hAl) (by rw [hsp11f]; exact hGe8) hdf11f
          (by dsimp only [cxxDeleteBlockSpec]; omega) (hdel oldData oldCap h24 heven)
          fun rb124 hsp124' hdf124' hrbx124' hrbp124' _ _ hr14_124' hr15_124' => ?_)
      · dsimp only [cxxDeleteBlockSpec]; rw [hsp11f]
        have ha : (readCallConvArgs sysv6Cc rb11f).take 2 = [.int .w64 oldData, .int .w64 (BitVec.ofNat 64 oldCap)] := by
          change [Val.int .w64 (rb11f.readReg64 .rdi), Val.int .w64 (rb11f.readReg64 .rsi)] = _
          dsimp only [rb11f, rb11a]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq, hw2,
            readReg64_writeReg64_eq, hmask]
        rw [ha]; exact X86.Entails.trans (by sep_perm)
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left ⟨rfl, hdne⟩ X86.Entails.rfl))))))
      dsimp only [cxxDeleteBlockSpec]; rw [hsp11f]
      refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rb124 ∗ X86.ptsToUninit strPtr 24 ∗
            X86.ptsTo newPtr .full out ∗ X86.ptsToU8 (newPtr + BitVec.ofNat 64 out.length) .full 0#8 ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 (out.length + 1)) (newCap - (out.length + 1)) ∗
            block newPtr newCap ∗ heapPost ∗ X86.ptsTo pNew qNew newBytes ∗
            X86.ptsToU64 (rb.readReg64 .rsp - 88#64) .full w2 ∗
            X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 8#64) .full (w0 &&& 0xfffffffffffffffe#64) ∗
            X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 16#64) .full w0 ∗
            X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 24#64) .full (BitVec.ofNat 64 nDel) ∗
            X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 32#64) .full (BitVec.ofNat 64 bs.length) ∗
            X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
            X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
            Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 88#64) (cap - 88) ∗
            X86.retSlot (rb.readReg64 .rsp) retAddr ∗ ctx) ∗ _) (X86.sepConj_elim_left _ _))
        (h124 rb124 (hsp124'.trans hsp11f) hdf124'
          (by rw [hrbx124']; dsimp only [rb11f, rb11a]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregs114, hrbx10a])
          (by rw [hrbp124']; dsimp only [rb11f, rb11a]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregs114, hrbp10a])
          (by rw [hr14_124']; dsimp only [rb11f, rb11a]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregs114, hr14_10a])
          (by rw [hr15_124']; dsimp only [rb11f, rb11a]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregs114, hr15_10a]))
  -- 0x124..ret: write Long header, reclaim 40-byte local frame, epilogue6_ret
  intro rb124 hsp124 hdf124 hrbx124 hrbp124 hr14_124 hr15_124
  have h24Split : X86.ptsToUninit strPtr 24 =
      (X86.ptsToUninit strPtr 8 ∗ X86.ptsToUninit (strPtr + 8#64) 8 ∗ X86.ptsToUninit (strPtr + 16#64) 8) := by
    rw [show (24 : Nat) = 8 + (8 + 8) from rfl, X86.ptsToUninit_add (by omega),
      X86.ptsToUninit_add (by omega), BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]
  rw [h24Split]
  refine k_or_ri64 (atom := gAtom) (off := 0x124) (bs := [0x48#8, 0x83#8, 0xcd#8, 0x01#8]) (dst := .rbp)
    (imm := 1#64) (vd := BitVec.ofNat 64 newCap) hext hreal (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) hrbp124 fun rb128 hregs128 hdf128 => ?_
  have hrbx128 : rb128.readReg64 .rbx = strPtr := by
    rw [readReg64_of_regs_eq hregs128, readReg64_writeReg64_ne _ (by decide), hrbx124]
  refine X86.Reaches.mono_pre (by rw [BitVec.add_zero]; sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rb128 ∗ X86.ptsToUninit (strPtr + 0#64) 8 ∗ _)
    (k_store_u64_uninit (atom := gAtom) (off := 0x128) (bs := [0x48#8, 0x89#8, 0x2b#8]) (baseR := .rbx) (src := .rbp)
      (disp := 0#64) (vb := strPtr) (vs := BitVec.ofNat 64 newCap ||| 1#64) (rb := rb128) hext hreal
      (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hrbx128
      (by rw [readReg64_of_regs_eq hregs128, readReg64_writeReg64_eq]) ?_)
  rw [BitVec.add_zero]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rb128 ∗ X86.ptsToUninit (strPtr + 8#64) 8 ∗ _)
    (k_store_u64_uninit (atom := gAtom) (off := 0x12b) (bs := [0x4c#8, 0x89#8, 0x73#8, 0x08#8]) (baseR := .rbx) (src := .r14)
      (disp := 8#64) (vb := strPtr) (vs := BitVec.ofNat 64 out.length) (rb := rb128) hext hreal
      (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hrbx128
      (by rw [readReg64_of_regs_eq hregs128, readReg64_writeReg64_ne _ (by decide), hr14_124]) ?_)
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rb128 ∗ X86.ptsToUninit (strPtr + 16#64) 8 ∗ _)
    (k_store_u64_uninit (atom := gAtom) (off := 0x12f) (bs := [0x4c#8, 0x89#8, 0x7b#8, 0x10#8]) (baseR := .rbx) (src := .r15)
      (disp := 16#64) (vb := strPtr) (vs := newPtr) (rb := rb128) hext hreal
      (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hrbx128
      (by rw [readReg64_of_regs_eq hregs128, readReg64_writeReg64_ne _ (by decide), hr15_124]) ?_)
  have hReclaim : (X86.ptsToU64 (rb.readReg64 .rsp - 88#64) .full w2 ∗
      X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 8#64) .full (w0 &&& 0xfffffffffffffffe#64) ∗
      X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 16#64) .full w0 ∗
      X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 24#64) .full (BitVec.ofNat 64 nDel) ∗
      X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 32#64) .full (BitVec.ofNat 64 bs.length)) ⊢
      |==> X86.ptsToUninit (rb.readReg64 .rsp - 88#64) 40 := by
    have h1 : ∀ (a v : BitVec 64), X86.ptsToU64 a .full v ⊢ |==> X86.ptsToUninit a 8 := fun a v => by
      unfold X86.ptsToU64; simpa [AsmCore.leBytes64] using X86.ptsTo_to_uninit a (AsmCore.leBytes64 v)
    refine X86.Entails.trans (X86.sepConj_mono (h1 _ _) (X86.sepConj_mono (h1 _ _)
      (X86.sepConj_mono (h1 _ _) (X86.sepConj_mono (h1 _ _) (h1 _ _))))) ?_
    refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
      (X86.sepConj_mono X86.Entails.rfl (X86.bupd_sepConj _ _)))) ?_
    refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl (X86.bupd_sepConj _ _))) ?_
    refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.bupd_sepConj _ _)) ?_
    refine X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono ?_)
    have e1 : rb.readReg64 .rsp - 88#64 + 32#64 = rb.readReg64 .rsp - 88#64 + 24#64 + 8#64 := by bv_omega
    have e2 : rb.readReg64 .rsp - 88#64 + 24#64 = rb.readReg64 .rsp - 88#64 + 16#64 + 8#64 := by bv_omega
    have e3 : rb.readReg64 .rsp - 88#64 + 16#64 = rb.readReg64 .rsp - 88#64 + 8#64 + 8#64 := by bv_omega
    rw [e1, ← X86.ptsToUninit_add (by omega), e2, ← X86.ptsToUninit_add (by omega),
      e3, ← X86.ptsToUninit_add (by omega), ← X86.ptsToUninit_add (by omega)]; exact X86.Entails.rfl
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm) (X86.sepConj_mono_left _ hReclaim)) ?_
  refine X86.reaches_bupd (X86.Entails.trans (X86.bupd_frame_r _ _) X86.Entails.rfl) ?_
  refine X86.Reaches.mono_pre (by sep_perm)
    (epilogue6_ret (atom := gAtom) (off := 0x133) (loc := 40) (locByte := 0x28#8)
      (rb := rb128) (rbOrig := rb) (retAddr := retAddr) (cap := cap)
      (PostRes := X86.ptsToU64 strPtr .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
        X86.ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 out.length) ∗
        X86.ptsToU64 (strPtr + 16#64) .full newPtr ∗ X86.ptsTo newPtr .full out ∗
        X86.ptsToU8 (newPtr + BitVec.ofNat 64 out.length) .full 0#8 ∗
        X86.ptsToUninit (newPtr + BitVec.ofNat 64 (out.length + 1)) (newCap - (out.length + 1)) ∗
        block newPtr newCap ∗ heapPost ∗ X86.ptsTo pNew qNew newBytes ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗ ctx)
      (postFun := fun _ => X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
        LibcxxStringAt block strPtr out ∗ X86.ptsTo pNew qNew newBytes ∗ heapPost)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by omega) h264
      (by rw [readReg64_of_regs_eq hregs128, readReg64_writeReg64_ne _ (by decide), hsp124])
      (by rw [hdf128, hdf124, hdf])
      (fun _ _ => by
        have hLong : (X86.ptsToU64 strPtr .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
            X86.ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 out.length) ∗
            X86.ptsToU64 (strPtr + 16#64) .full newPtr ∗ X86.ptsTo newPtr .full out ∗
            X86.ptsToU8 (newPtr + BitVec.ofNat 64 out.length) .full 0#8 ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 (out.length + 1)) (newCap - (out.length + 1)) ∗
            block newPtr newCap) ⊢ LibcxxStringAt block strPtr out := by
          refine X86.Entails.trans ?_ (libcxxStringAt_of_long block strPtr out newCap newPtr)
          unfold LibcxxStringLongAt
          refine X86.pure_sepConj_intro_left ⟨hNewCapEven, hNewCapGe24, by omega, hNewNe, hNewVa⟩ ?_
          conv => rhs; rw [X86.ptsTo_append (by simp only [List.length_singleton]; omega)]
          unfold X86.ptsToU8; sep_perm
        exact X86.Entails.trans (by sep_perm :
            _ ⊢ (X86.ptsToU64 strPtr .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
              X86.ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 out.length) ∗
              X86.ptsToU64 (strPtr + 16#64) .full newPtr ∗ X86.ptsTo newPtr .full out ∗
              X86.ptsToU8 (newPtr + BitVec.ofNat 64 out.length) .full 0#8 ∗
              X86.ptsToUninit (newPtr + BitVec.ofNat 64 (out.length + 1)) (newCap - (out.length + 1)) ∗
              block newPtr newCap) ∗
              (X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
               X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗ X86.ptsTo pNew qNew newBytes ∗ heapPost) ∗ ctx)
          (X86.Entails.trans (X86.sepConj_mono hLong (X86.sepConj_elim_left _ _)) (by sep_perm))))

private theorem g_suffix_d4 {cfg : RunCfg} {pl : LinkPlacement} {ctx heapMid heapPost : X86.SepProp}
    [X86.SepPersistent ctx] {block : BitVec 64 → Nat → X86.SepProp}
    {strPtr newPtr oldData srcPtr pNew retAddr w0 w2 : BitVec 64} {qNew : Dfrac}
    {bs newBytes : List (BitVec 8)} {nCopy nDel oldCap newCap memmoveStack delStack cap : Nat}
    {rb rbd4 : X86Regs} {slice : List (BitVec 8)} {isLong : Bool} {RestSrc : X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice gAtom pl slice = true)
    (hdefMem : pl.isUndefWeakTarget (.sym "memmove" false) = false)
    (hdefDel : pl.isUndefWeakTarget (.sym "_ZdlPvm" false) = false) (hSsoGrow : heapMid ⊢ heapPost)
    (hnd : nCopy + nDel ≤ bs.length) (hbs64 : bs.length < 2 ^ 64)
    (hNewCapEven : newCap % 2 = 0) (hNewCapGe24 : 24 ≤ newCap)
    (hNewCapGt : bs.length - nDel + newBytes.length < newCap) (hNewNe : newPtr ≠ 0#64)
    (hNewVa : newPtr.toNat + newCap ≤ X86.X86_USER_VA_LIMIT.toNat)
    (hdf : rb.rflags.df = false) (hcap : 96 + max memmoveStack delStack ≤ cap)
    (hAl : X86.rspAligned16 (rb.readReg64 .rsp - 88#64)) (hGe8 : 8 ≤ (rb.readReg64 .rsp - 88#64).toNat)
    (h264 : cap ≤ 2 ^ 64)
    (hmemmove : ∀ (dst src : BitVec 64) (sliceBs : List (BitVec 8)),
      FnSpecAt cfg (pl.symAddr "memmove") ctx (memmoveUninitSpec dst src .full sliceBs memmoveStack))
    (hdel : ∀ oldPtr oc, 24 ≤ oc → oc % 2 = 0 →
      FnSpecAt cfg (pl.symAddr "_ZdlPvm") ctx (cxxDeleteBlockSpec heapMid heapPost block oldPtr oc delStack))
    (hInv : if isLong then 24 ≤ oldCap ∧ oldCap % 2 = 0 ∧ w0 = (BitVec.ofNat 64 oldCap ||| 1#64) ∧ w2 = oldData ∧ oldData ≠ 0#64
      else w0.truncate 8 = BitVec.ofNat 8 (bs.length * 2) ∧ bs.length ≤ 22)
    (hSrcUninit : (X86.ptsTo (srcPtr + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) ∗ RestSrc) ⊢
      |==> (X86.ptsToUninit strPtr 24 ∗ if isLong then X86.ptsToUninit oldData oldCap ∗ block oldData oldCap else X86.emp))
    (hsp : rbd4.readReg64 .rsp = rb.readReg64 .rsp - 88#64) (hdfd4 : rbd4.rflags.df = false)
    (hrbx : rbd4.readReg64 .rbx = strPtr) (hrbp : rbd4.readReg64 .rbp = BitVec.ofNat 64 newCap)
    (hr12 : rbd4.readReg64 .r12 = BitVec.ofNat 64 nCopy) (hr13 : rbd4.readReg64 .r13 = srcPtr)
    (hr14 : rbd4.readReg64 .r14 = BitVec.ofNat 64 newBytes.length) (hr15 : rbd4.readReg64 .r15 = newPtr) :
    let out := bs.take nCopy ++ newBytes ++ bs.drop (nCopy + nDel)
    X86.Reaches cfg (pl.atomAddr gAtom.id + 0xd4#64)
      (X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rbd4 ∗
        X86.ptsTo (srcPtr + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) ∗ RestSrc ∗
        X86.ptsTo newPtr .full (bs.take nCopy ++ newBytes) ∗
        X86.ptsToUninit (newPtr + BitVec.ofNat 64 (nCopy + newBytes.length)) (bs.length - (nCopy + nDel)) ∗
        X86.ptsToUninit (newPtr + BitVec.ofNat 64 out.length) (newCap - out.length) ∗
        block newPtr newCap ∗ heapMid ∗ X86.ptsTo pNew qNew newBytes ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64) .full w2 ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 8#64) .full (w0 &&& 0xfffffffffffffffe#64) ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 16#64) .full w0 ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 24#64) .full (BitVec.ofNat 64 nDel) ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 32#64) .full (BitVec.ofNat 64 bs.length) ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
        Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 88#64) (cap - 88) ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ ctx)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb',
        ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
        LibcxxStringAt block strPtr out ∗ X86.ptsTo pNew qNew newBytes ∗ heapPost) := by
  intro out
  have hlim : X86.X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rbd4 ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 24#64) .full (BitVec.ofNat 64 nDel) ∗ _)
    (k_mov_rm64 (atom := gAtom) (off := 0xd4) (bs := [0x48#8, 0x8b#8, 0x4c#8, 0x24#8, 0x18#8]) (dst := .rcx) (baseR := .rsp)
      (disp := 24#64) (vb := rb.readReg64 .rsp - 88#64) (v := BitVec.ofNat 64 nDel) (rb := rbd4) (q := .full)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hsp ?_)
  refine k_lea_r64_sib1 (atom := gAtom) (off := 0xd9) (bs := [0x4a#8, 0x8d#8, 0x04#8, 0x21#8])
    (dst := .rax) (baseR := .rcx) (idxR := .r12) (disp := 0#64) (vb := BitVec.ofNat 64 nDel) (vi := BitVec.ofNat 64 nCopy)
    hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (readReg64_writeReg64_eq _ _ _) (by rw [readReg64_writeReg64_ne _ (by decide), hr12]) ?_
  rw [BitVec.add_zero, ← BitVec.ofNat_add, Nat.add_comm nDel nCopy]
  let rbdd := (rbd4.writeReg64 .rcx (BitVec.ofNat 64 nDel)).writeReg64 .rax (BitVec.ofNat 64 (nCopy + nDel))
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rbdd ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 32#64) .full (BitVec.ofNat 64 bs.length) ∗ _)
    (k_mov_rm64 (atom := gAtom) (off := 0xdd) (bs := [0x48#8, 0x8b#8, 0x54#8, 0x24#8, 0x20#8]) (dst := .rdx) (baseR := .rsp)
      (disp := 32#64) (vb := rb.readReg64 .rsp - 88#64) (v := BitVec.ofNat 64 bs.length) (rb := rbdd) (q := .full)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by dsimp only [rbdd]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hsp]) ?_)
  refine k_sub_rr (atom := gAtom) (off := 0xe2) (bs := [0x48#8, 0x29#8, 0xc2#8]) (dst := .rdx) (src := .rax)
    (vd := BitVec.ofNat 64 bs.length) (vs := BitVec.ofNat 64 (nCopy + nDel))
    hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (readReg64_writeReg64_eq _ _ _) (by rw [readReg64_writeReg64_ne _ (by decide)]; dsimp only [rbdd]; exact readReg64_writeReg64_eq _ _ _) ?_
  rw [bv64_sub_ofNat hnd hbs64]
  let rbe5 : X86Regs := { (rbdd.writeReg64 .rdx (BitVec.ofNat 64 bs.length)).writeReg64 .rdx (BitVec.ofNat 64 (bs.length - (nCopy + nDel))) with
    rflags := (computeSub .Q64 (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 (nCopy + nDel)) false
      (rbdd.writeReg64 .rdx (BitVec.ofNat 64 bs.length)).rflags.df).2 }
  have hspE5 : rbe5.readReg64 .rsp = rb.readReg64 .rsp - 88#64 := by
    dsimp only [rbe5, rbdd]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide),
      readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hsp]
  have hdfE5 : rbe5.rflags.df = false := by dsimp only [rbe5, rbdd]; simp [computeSub_df, rflags_writeReg64, hdfd4]
  have hrbxE5 : rbe5.readReg64 .rbx = strPtr := by
    dsimp only [rbe5, rbdd]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide),
      readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrbx]
  have hrbpE5 : rbe5.readReg64 .rbp = BitVec.ofNat 64 newCap := by
    dsimp only [rbe5, rbdd]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide),
      readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrbp]
  have hr12E5 : rbe5.readReg64 .r12 = BitVec.ofNat 64 nCopy := by
    dsimp only [rbe5, rbdd]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide),
      readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hr12]
  have hr14E5 : rbe5.readReg64 .r14 = BitVec.ofNat 64 newBytes.length := by
    dsimp only [rbe5, rbdd]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide),
      readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hr14]
  have hr15E5 : rbe5.readReg64 .r15 = newPtr := by
    dsimp only [rbe5, rbdd]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide),
      readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hr15]
  have hrdxE5 : rbe5.readReg64 .rdx = BitVec.ofNat 64 (bs.length - (nCopy + nDel)) := by
    dsimp only [rbe5]; rw [readReg64_mk_flags, readReg64_writeReg64_eq]
  by_cases hsuf0 : bs.length = nCopy + nDel
  · have hEq : evalCond .e rbe5.rflags = true := by
      dsimp only [rbe5]; rw [hsuf0, evalCond_e_sub64]; simp
    g_jt 0xe5, 0x104, [0x74#8, 0x1d#8], .e, 0x1d#64, hEq
    have hdrop0 : bs.drop (nCopy + nDel) = [] := List.drop_eq_nil_of_le (by omega)
    have houtEq : out = bs.take nCopy ++ newBytes := by dsimp only [out]; rw [hdrop0, List.append_nil]
    have hUn0 : X86.ptsToUninit (newPtr + BitVec.ofNat 64 (nCopy + newBytes.length)) (bs.length - (nCopy + nDel)) = X86.emp := by
      rw [show bs.length - (nCopy + nDel) = 0 by omega, X86.ptsToUninit_zero]
    rw [hUn0]
    refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm) (X86.sepConj_mono_left _ hSrcUninit)) ?_
    refine X86.reaches_bupd (X86.Entails.trans (X86.bupd_frame_r _ _) X86.Entails.rfl) ?_
    refine X86.Reaches.mono_pre (X86.Entails.trans (by rw [← houtEq]; sep_perm :
        _ ⊢ (X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rbe5 ∗
          X86.ptsToUninit strPtr 24 ∗
          (if isLong then X86.ptsToUninit oldData oldCap ∗ block oldData oldCap else X86.emp) ∗
          X86.ptsTo newPtr .full out ∗ X86.ptsToUninit (newPtr + BitVec.ofNat 64 out.length) (newCap - out.length) ∗
          block newPtr newCap ∗ heapMid ∗ X86.ptsTo pNew qNew newBytes ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64) .full w2 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 8#64) .full (w0 &&& 0xfffffffffffffffe#64) ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 16#64) .full w0 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 24#64) .full (BitVec.ofNat 64 nDel) ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 32#64) .full (BitVec.ofNat 64 bs.length) ∗
          X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
          X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
          Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 88#64) (cap - 88) ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ ctx) ∗ _) (X86.sepConj_elim_left _ _))
      (g_finish_104 hext hreal hdefDel hSsoGrow hnd hNewCapEven hNewCapGe24 hNewCapGt hNewNe hNewVa hdf (by omega)
        hAl hGe8 h264 hdel hInv hspE5 hdfE5 hrbxE5 hrbpE5 hr12E5 hr14E5 hr15E5 hrdxE5)
  · have hNe : evalCond .e rbe5.rflags = false := by
      dsimp only [rbe5]; rw [evalCond_e_sub64]
      have hne : BitVec.ofNat 64 bs.length ≠ BitVec.ofNat 64 (nCopy + nDel) := by
        intro h; have h1 := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs64, Nat.mod_eq_of_lt (by omega)] at h1; omega
      exact beq_eq_false_iff_ne.mpr hne
    g_jf 0xe5, [0x74#8, 0x1d#8], .e, 0x1d#64, hNe
    g_mov 0xe7, [0x4c#8, 0x89#8, 0xff#8], .rdi, .r15, newPtr, hr15E5
    refine k_add_rr_ext (atom := gAtom) (off := 0xea) (bs := [0x4c#8, 0x01#8, 0xe7#8]) (dst := .rdi) (src := .r12)
      (vd := newPtr) (vs := BitVec.ofNat 64 nCopy) hext hreal (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide) (readReg64_writeReg64_eq _ _ _) (by rw [readReg64_writeReg64_ne _ (by decide), hr12E5])
      fun rbed hregED hdfED => ?_
    refine k_add_rr_ext (atom := gAtom) (off := 0xed) (bs := [0x4c#8, 0x01#8, 0xf7#8]) (dst := .rdi) (src := .r14)
      (vd := newPtr + BitVec.ofNat 64 nCopy) (vs := BitVec.ofNat 64 newBytes.length) hext hreal (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by rw [readReg64_of_regs_eq hregED, readReg64_writeReg64_eq])
      (by rw [readReg64_of_regs_eq hregED, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hr14E5])
      fun rbf0 hregF0 hdfF0 => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hregF0
    have hr13E5 : rbe5.readReg64 .r13 = srcPtr := by
      dsimp only [rbe5, rbdd]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hr13]
    have hrcxE5 : rbe5.readReg64 .rcx = BitVec.ofNat 64 nDel := by
      dsimp only [rbe5, rbdd]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
    refine k_add_rr_ext (atom := gAtom) (off := 0xf0) (bs := [0x4d#8, 0x01#8, 0xe5#8]) (dst := .r13) (src := .r12)
      (vd := srcPtr) (vs := BitVec.ofNat 64 nCopy) hext hreal (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
      (by rw [readReg64_of_regs_eq hregF0, readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregED,
            readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hr13E5])
      (by rw [readReg64_of_regs_eq hregF0, readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregED,
            readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hr12E5])
      fun rbf3 hregF3 hdfF3 => ?_
    refine k_add_rr_ext (atom := gAtom) (off := 0xf3) (bs := [0x49#8, 0x01#8, 0xcd#8]) (dst := .r13) (src := .rcx)
      (vd := srcPtr + BitVec.ofNat 64 nCopy) (vs := BitVec.ofNat 64 nDel) hext hreal (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by rw [readReg64_of_regs_eq hregF3, readReg64_writeReg64_eq])
      (by rw [readReg64_of_regs_eq hregF3, readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregF0,
            readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregED,
            readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrcxE5])
      fun rbf6 hregF6 hdfF6 => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hregF6
    g_mov 0xf6, [0x4c#8, 0x89#8, 0xee#8], .rsi, .r13, (srcPtr + BitVec.ofNat 64 (nCopy + nDel)),
      (by rw [readReg64_of_regs_eq hregF6, readReg64_writeReg64_eq])
    g_mov 0xf9, [0x49#8, 0x89#8, 0xd5#8], .r13, .rdx, (BitVec.ofNat 64 (bs.length - (nCopy + nDel))),
      (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregF6, readReg64_writeReg64_ne _ (by decide),
            readReg64_of_regs_eq hregF3, readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregF0,
            readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregED,
            readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdxE5])
    let rbfc := (rbf6.writeReg64 .rsi (srcPtr + BitVec.ofNat 64 (nCopy + nDel))).writeReg64 .r13
      (BitVec.ofNat 64 (bs.length - (nCopy + nDel)))
    have hfcOther : ∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .r13 → rbfc.readReg64 r = rbe5.readReg64 r := fun r h1 h2 h3 => by
      dsimp only [rbfc]; rw [readReg64_writeReg64_ne _ h3.symm, readReg64_writeReg64_ne _ h2.symm,
        readReg64_of_regs_eq hregF6, readReg64_writeReg64_ne _ h3.symm, readReg64_of_regs_eq hregF3,
        readReg64_writeReg64_ne _ h3.symm, readReg64_of_regs_eq hregF0, readReg64_writeReg64_ne _ h1.symm,
        readReg64_of_regs_eq hregED, readReg64_writeReg64_ne _ h1.symm, readReg64_writeReg64_ne _ h1.symm]
    have hspFC : rbfc.readReg64 .rsp = rb.readReg64 .rsp - 88#64 := by rw [hfcOther _ (by decide) (by decide) (by decide), hspE5]
    have hdfFC : rbfc.rflags.df = false := by
      dsimp only [rbfc]; rw [rflags_writeReg64, rflags_writeReg64, hdfF6, hdfF3, hdfF0, hdfED, rflags_writeReg64, hdfE5]
    have hrdiFC : rbfc.readReg64 .rdi = newPtr + BitVec.ofNat 64 (nCopy + newBytes.length) := by
      dsimp only [rbfc]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_of_regs_eq hregF6, readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregF3,
        readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregF0, readReg64_writeReg64_eq]
    have hsufLen : (bs.drop (nCopy + nDel)).length = bs.length - (nCopy + nDel) := List.length_drop
    refine X86.Reaches.mono_pre ?_
      (call_rel32_any (atom := gAtom) (off := 0xfc) (sym := "memmove") (weak := false)
        (calleeSpec := memmoveUninitSpec (newPtr + BitVec.ofNat 64 (nCopy + newBytes.length))
          (srcPtr + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) memmoveStack)
        (rb := rbfc) (cap := cap - 88)
        (F := RestSrc ∗ X86.ptsTo newPtr .full (bs.take nCopy ++ newBytes) ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 out.length) (newCap - out.length) ∗
          block newPtr newCap ∗ heapMid ∗ X86.ptsTo pNew qNew newBytes ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64) .full w2 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 8#64) .full (w0 &&& 0xfffffffffffffffe#64) ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 16#64) .full w0 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 24#64) .full (BitVec.ofNat 64 nDel) ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 32#64) .full (BitVec.ofNat 64 bs.length) ∗
          X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
          X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
          Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.retSlot (rb.readReg64 .rsp) retAddr)
        hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) hdefMem rfl rfl rfl
        (by rw [hspFC]; exact hAl) (by rw [hspFC]; exact hGe8) hdfFC
        (by dsimp only [memmoveUninitSpec]; omega) (hmemmove _ _ _)
        fun rb101 hsp101' hdf101' hrbx101' hrbp101' hr12_101' hr13_101' hr14_101' hr15_101' => ?_)
    · dsimp only [memmoveUninitSpec]; rw [hspFC, hsufLen]
      have ha : (readCallConvArgs sysv6Cc rbfc).take 3 =
          [.int .w64 (newPtr + BitVec.ofNat 64 (nCopy + newBytes.length)),
           .int .w64 (srcPtr + BitVec.ofNat 64 (nCopy + nDel)),
           .int .w64 (BitVec.ofNat 64 (bs.length - (nCopy + nDel)))] := by
        change [Val.int .w64 (rbfc.readReg64 .rdi), Val.int .w64 (rbfc.readReg64 .rsi), Val.int .w64 (rbfc.readReg64 .rdx)] = _
        have hrsiFC : rbfc.readReg64 .rsi = srcPtr + BitVec.ofNat 64 (nCopy + nDel) := by
          dsimp only [rbfc]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
        rw [hrdiFC, hrsiFC, hfcOther _ (by decide) (by decide) (by decide), hrdxE5]
      rw [ha]; exact X86.Entails.trans (by sep_perm)
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left rfl X86.Entails.rfl))))))
    dsimp only [memmoveUninitSpec]; rw [hspFC]
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rb101 ∗ _) ?_
    g_mov 0x101, [0x4c#8, 0x89#8, 0xea#8], .rdx, .r13, (BitVec.ofNat 64 (bs.length - (nCopy + nDel))),
      (by rw [hr13_101']; dsimp only [rbfc]; exact readReg64_writeReg64_eq _ _ _)
    have hJoinOut : (X86.ptsTo newPtr .full (bs.take nCopy ++ newBytes) ∗
        X86.ptsTo (newPtr + BitVec.ofNat 64 (nCopy + newBytes.length)) .full (bs.drop (nCopy + nDel))) =
        X86.ptsTo newPtr .full out := by
      have hl : (bs.take nCopy ++ newBytes).length = nCopy + newBytes.length := by simp; omega
      conv => rhs; dsimp only [out]; rw [X86.ptsTo_append (by rw [hl, List.length_drop]; omega), hl]
    refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm) (X86.sepConj_mono_left _ hSrcUninit)) ?_
    refine X86.reaches_bupd (X86.Entails.trans (X86.bupd_frame_r _ _) X86.Entails.rfl) ?_
    refine X86.Reaches.mono_pre (X86.Entails.trans (by rw [← hJoinOut]; sep_perm :
        _ ⊢ (X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn (rb101.writeReg64 .rdx (BitVec.ofNat 64 (bs.length - (nCopy + nDel)))) ∗
          X86.ptsToUninit strPtr 24 ∗
          (if isLong then X86.ptsToUninit oldData oldCap ∗ block oldData oldCap else X86.emp) ∗
          X86.ptsTo newPtr .full out ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 out.length) (newCap - out.length) ∗
          block newPtr newCap ∗ heapMid ∗ X86.ptsTo pNew qNew newBytes ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64) .full w2 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 8#64) .full (w0 &&& 0xfffffffffffffffe#64) ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 16#64) .full w0 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 24#64) .full (BitVec.ofNat 64 nDel) ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 32#64) .full (BitVec.ofNat 64 bs.length) ∗
          X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
          X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
          Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 88#64) (cap - 88) ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ ctx) ∗ _) (X86.sepConj_elim_left _ _))
      (g_finish_104 hext hreal hdefDel hSsoGrow hnd hNewCapEven hNewCapGe24 hNewCapGt hNewNe hNewVa hdf (by omega)
        hAl hGe8 h264 hdel hInv
        (by rw [readReg64_writeReg64_ne _ (by decide), hsp101', hspFC])
        (by rw [rflags_writeReg64, hdf101'])
        (by rw [readReg64_writeReg64_ne _ (by decide), hrbx101', hfcOther _ (by decide) (by decide) (by decide), hrbxE5])
        (by rw [readReg64_writeReg64_ne _ (by decide), hrbp101', hfcOther _ (by decide) (by decide) (by decide), hrbpE5])
        (by rw [readReg64_writeReg64_ne _ (by decide), hr12_101', hfcOther _ (by decide) (by decide) (by decide), hr12E5])
        (by rw [readReg64_writeReg64_ne _ (by decide), hr14_101', hfcOther _ (by decide) (by decide) (by decide), hr14E5])
        (by rw [readReg64_writeReg64_ne _ (by decide), hr15_101', hfcOther _ (by decide) (by decide) (by decide), hr15E5])
        (readReg64_writeReg64_eq _ _ _))

private theorem g_copy_be {cfg : RunCfg} {pl : LinkPlacement} {ctx heapMid heapPost : X86.SepProp}
    [X86.SepPersistent ctx] {block : BitVec 64 → Nat → X86.SepProp}
    {strPtr newPtr oldData srcPtr pNew retAddr w0 w2 : BitVec 64} {qNew : Dfrac}
    {bs newBytes : List (BitVec 8)} {nCopy nDel oldCap newCap memmoveStack memcpyStack delStack cap : Nat}
    {rb rbbe : X86Regs} {slice : List (BitVec 8)} {isLong : Bool} {RestSrc : X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice gAtom pl slice = true)
    (hdefMem : pl.isUndefWeakTarget (.sym "memmove" false) = false)
    (hdefCpy : pl.isUndefWeakTarget (.sym "memcpy" false) = false)
    (hdefDel : pl.isUndefWeakTarget (.sym "_ZdlPvm" false) = false) (hSsoGrow : heapMid ⊢ heapPost)
    (hnd : nCopy + nDel ≤ bs.length) (hbs64 : bs.length < 2 ^ 64)
    (hNewCapEven : newCap % 2 = 0) (hNewCapGe24 : 24 ≤ newCap)
    (hNewCapGt : bs.length - nDel + newBytes.length < newCap) (hNewNe : newPtr ≠ 0#64)
    (hNewVa : newPtr.toNat + newCap ≤ X86.X86_USER_VA_LIMIT.toNat)
    (hdf : rb.rflags.df = false) (hcap : 96 + max memmoveStack (max memcpyStack delStack) ≤ cap)
    (hAl : X86.rspAligned16 (rb.readReg64 .rsp - 88#64)) (hGe8 : 8 ≤ (rb.readReg64 .rsp - 88#64).toNat)
    (h264 : cap ≤ 2 ^ 64)
    (hmemmove : ∀ (dst src : BitVec 64) (sliceBs : List (BitVec 8)),
      FnSpecAt cfg (pl.symAddr "memmove") ctx (memmoveUninitSpec dst src .full sliceBs memmoveStack))
    (hmemcpy : ∀ dst, FnSpecAt cfg (pl.symAddr "memcpy") ctx (memcpyUninitSpec dst pNew qNew newBytes memcpyStack))
    (hdel : ∀ oldPtr oc, 24 ≤ oc → oc % 2 = 0 →
      FnSpecAt cfg (pl.symAddr "_ZdlPvm") ctx (cxxDeleteBlockSpec heapMid heapPost block oldPtr oc delStack))
    (hInv : if isLong then 24 ≤ oldCap ∧ oldCap % 2 = 0 ∧ w0 = (BitVec.ofNat 64 oldCap ||| 1#64) ∧ w2 = oldData ∧ oldData ≠ 0#64
      else w0.truncate 8 = BitVec.ofNat 8 (bs.length * 2) ∧ bs.length ≤ 22)
    (hSrcUninit : (X86.ptsTo (srcPtr + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) ∗ RestSrc) ⊢
      |==> (X86.ptsToUninit strPtr 24 ∗ if isLong then X86.ptsToUninit oldData oldCap ∗ block oldData oldCap else X86.emp))
    (hsp : rbbe.readReg64 .rsp = rb.readReg64 .rsp - 88#64) (hdfbe : rbbe.rflags.df = false)
    (hrbx : rbbe.readReg64 .rbx = strPtr) (hrbp : rbbe.readReg64 .rbp = BitVec.ofNat 64 newCap)
    (hr12 : rbbe.readReg64 .r12 = BitVec.ofNat 64 nCopy) (hr13 : rbbe.readReg64 .r13 = srcPtr)
    (hr14 : rbbe.readReg64 .r14 = BitVec.ofNat 64 newBytes.length) (hr15 : rbbe.readReg64 .r15 = newPtr) :
    let out := bs.take nCopy ++ newBytes ++ bs.drop (nCopy + nDel)
    X86.Reaches cfg (pl.atomAddr gAtom.id + 0xbe#64)
      (X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rbbe ∗
        X86.ptsTo (srcPtr + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) ∗ RestSrc ∗
        X86.ptsTo newPtr .full (bs.take nCopy) ∗
        X86.ptsToUninit (newPtr + BitVec.ofNat 64 nCopy) newBytes.length ∗
        X86.ptsToUninit (newPtr + BitVec.ofNat 64 (nCopy + newBytes.length)) (bs.length - (nCopy + nDel)) ∗
        X86.ptsToUninit (newPtr + BitVec.ofNat 64 out.length) (newCap - out.length) ∗
        block newPtr newCap ∗ heapMid ∗ X86.ptsTo pNew qNew newBytes ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64) .full w2 ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 8#64) .full (w0 &&& 0xfffffffffffffffe#64) ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 16#64) .full w0 ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 24#64) .full (BitVec.ofNat 64 nDel) ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 32#64) .full (BitVec.ofNat 64 bs.length) ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
        Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 88#64) (cap - 88) ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ ctx)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb',
        ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
        LibcxxStringAt block strPtr out ∗ X86.ptsTo pNew qNew newBytes ∗ heapPost) := by
  intro out
  have hlim : X86.X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl
  refine k_test_rr (atom := gAtom) (off := 0xbe) (bs := [0x4d#8, 0x85#8, 0xf6#8]) (r := .r14)
    (v := BitVec.ofNat 64 newBytes.length) hext hreal (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) hr14 fun rbc1 hagC1 => ?_
  rcases agreeExcept_af_all hagC1 with ⟨hregsC1, _, _, hdfC1', hzfC1, _, _, _⟩
  dsimp only at hregsC1
  have hdfC1 : rbc1.rflags.df = false := hdfC1'.trans hdfbe
  by_cases hnew0 : newBytes.length = 0
  · have hnil : newBytes = [] := List.eq_nil_of_length_eq_zero hnew0
    have heC1 : evalCond .e rbc1.rflags = true := by
      rw [evalCond, hzfC1, hnew0]; rfl
    g_jt 0xc1, 0xd4, [0x74#8, 0x11#8], .e, 0x11#64, heC1
    have hAppNil : bs.take nCopy ++ newBytes = bs.take nCopy := by rw [hnil, List.append_nil]
    have hUn0 : X86.ptsToUninit (newPtr + BitVec.ofNat 64 nCopy) newBytes.length = X86.emp := by
      rw [hnew0, X86.ptsToUninit_zero]
    rw [hUn0]
    refine X86.Reaches.mono_pre (X86.Entails.trans (by rw [hAppNil]; sep_perm :
        _ ⊢ (X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rbc1 ∗
          X86.ptsTo (srcPtr + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) ∗ RestSrc ∗
          X86.ptsTo newPtr .full (bs.take nCopy ++ newBytes) ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 (nCopy + newBytes.length)) (bs.length - (nCopy + nDel)) ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 out.length) (newCap - out.length) ∗
          block newPtr newCap ∗ heapMid ∗ X86.ptsTo pNew qNew newBytes ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64) .full w2 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 8#64) .full (w0 &&& 0xfffffffffffffffe#64) ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 16#64) .full w0 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 24#64) .full (BitVec.ofNat 64 nDel) ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 32#64) .full (BitVec.ofNat 64 bs.length) ∗
          X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
          X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
          Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 88#64) (cap - 88) ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ ctx) ∗ _) (X86.sepConj_elim_left _ _))
      (g_suffix_d4 hext hreal hdefMem hdefDel hSsoGrow hnd hbs64 hNewCapEven hNewCapGe24 hNewCapGt hNewNe hNewVa
        hdf (by omega) hAl hGe8 h264 hmemmove hdel hInv hSrcUninit
        (by rw [readReg64_of_regs_eq hregsC1, hsp]) hdfC1
        (by rw [readReg64_of_regs_eq hregsC1, hrbx]) (by rw [readReg64_of_regs_eq hregsC1, hrbp])
        (by rw [readReg64_of_regs_eq hregsC1, hr12]) (by rw [readReg64_of_regs_eq hregsC1, hr13])
        (by rw [readReg64_of_regs_eq hregsC1, hr14]) (by rw [readReg64_of_regs_eq hregsC1, hr15]))
  · have hneC1 : evalCond .e rbc1.rflags = false := by
      rw [evalCond, hzfC1]; dsimp only [computeLogicFlags]
      have hnz : BitVec.ofNat 64 newBytes.length ≠ 0#64 := by
        intro h; have h1 := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact hnew0 h1
      rw [show opSizeMask .Q64 = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
      exact beq_eq_false_iff_ne.mpr hnz
    g_jf 0xc1, [0x74#8, 0x11#8], .e, 0x11#64, hneC1
    have hsp68 : rb.readReg64 .rsp - 88#64 + 0x68#64 = rb.readReg64 .rsp + 16#64 := by bv_omega
    refine X86.Reaches.mono_pre (by rw [hsp68]; sep_perm :
        _ ⊢ X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rbc1 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 0x68#64) .full pNew ∗ _)
      (k_mov_rm64 (atom := gAtom) (off := 0xc3) (bs := [0x48#8, 0x8b#8, 0x74#8, 0x24#8, 0x68#8]) (dst := .rsi) (baseR := .rsp)
        (disp := 0x68#64) (vb := rb.readReg64 .rsp - 88#64) (v := pNew) (rb := rbc1) (q := .full)
        hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
        (by rw [readReg64_of_regs_eq hregsC1, hsp]) ?_)
    rw [hsp68]
    refine k_lea_r64_sib1 (atom := gAtom) (off := 0xc8) (bs := [0x4b#8, 0x8d#8, 0x3c#8, 0x27#8])
      (dst := .rdi) (baseR := .r15) (idxR := .r12) (disp := 0#64) (vb := newPtr) (vi := BitVec.ofNat 64 nCopy)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregsC1, hr15])
      (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregsC1, hr12]) ?_
    rw [BitVec.add_zero]
    g_mov 0xcc, [0x4c#8, 0x89#8, 0xf2#8], .rdx, .r14, (BitVec.ofNat 64 newBytes.length),
      (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregsC1, hr14])
    let rbcf := ((rbc1.writeReg64 .rsi pNew).writeReg64 .rdi (newPtr + BitVec.ofNat 64 nCopy)).writeReg64
      .rdx (BitVec.ofNat 64 newBytes.length)
    have hspCF : rbcf.readReg64 .rsp = rb.readReg64 .rsp - 88#64 := by
      dsimp only [rbcf]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregsC1, hsp]
    have hdfCF : rbcf.rflags.df = false := by
      dsimp only [rbcf]; rw [rflags_writeReg64, rflags_writeReg64, rflags_writeReg64, hdfC1]
    refine X86.Reaches.mono_pre ?_
      (call_rel32_any (atom := gAtom) (off := 0xcf) (sym := "memcpy") (weak := false)
        (calleeSpec := memcpyUninitSpec (newPtr + BitVec.ofNat 64 nCopy) pNew qNew newBytes memcpyStack)
        (rb := rbcf) (cap := cap - 88)
        (F := X86.ptsTo (srcPtr + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) ∗ RestSrc ∗
          X86.ptsTo newPtr .full (bs.take nCopy) ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 (nCopy + newBytes.length)) (bs.length - (nCopy + nDel)) ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 out.length) (newCap - out.length) ∗
          block newPtr newCap ∗ heapMid ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64) .full w2 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 8#64) .full (w0 &&& 0xfffffffffffffffe#64) ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 16#64) .full w0 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 24#64) .full (BitVec.ofNat 64 nDel) ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 32#64) .full (BitVec.ofNat 64 bs.length) ∗
          X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
          X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
          Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.retSlot (rb.readReg64 .rsp) retAddr)
        hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) hdefCpy rfl rfl rfl
        (by rw [hspCF]; exact hAl) (by rw [hspCF]; exact hGe8) hdfCF
        (by dsimp only [memcpyUninitSpec]; omega) (hmemcpy _)
        fun rbd4 hspD4' hdfD4' hrbxD4' hrbpD4' hr12D4' hr13D4' hr14D4' hr15D4' => ?_)
    · dsimp only [memcpyUninitSpec]; rw [hspCF]
      have ha : (readCallConvArgs sysv6Cc rbcf).take 3 =
          [.int .w64 (newPtr + BitVec.ofNat 64 nCopy), .int .w64 pNew, .int .w64 (BitVec.ofNat 64 newBytes.length)] := by
        change [Val.int .w64 (rbcf.readReg64 .rdi), Val.int .w64 (rbcf.readReg64 .rsi), Val.int .w64 (rbcf.readReg64 .rdx)] = _
        dsimp only [rbcf]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq,
          readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq, readReg64_writeReg64_eq]
      rw [ha]; exact X86.Entails.trans (by sep_perm)
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left rfl X86.Entails.rfl))))))
    dsimp only [memcpyUninitSpec]; rw [hspCF]
    have hJoinMid : (X86.ptsTo newPtr .full (bs.take nCopy) ∗ X86.ptsTo (newPtr + BitVec.ofNat 64 nCopy) .full newBytes) =
        X86.ptsTo newPtr .full (bs.take nCopy ++ newBytes) := by
      have hl : (bs.take nCopy).length = nCopy := by simp; omega
      rw [X86.ptsTo_append (by rw [hl]; omega), hl]
    refine X86.Reaches.mono_pre (X86.Entails.trans (by rw [← hJoinMid]; sep_perm :
        _ ⊢ (X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rbd4 ∗
          X86.ptsTo (srcPtr + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) ∗ RestSrc ∗
          X86.ptsTo newPtr .full (bs.take nCopy ++ newBytes) ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 (nCopy + newBytes.length)) (bs.length - (nCopy + nDel)) ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 out.length) (newCap - out.length) ∗
          block newPtr newCap ∗ heapMid ∗ X86.ptsTo pNew qNew newBytes ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64) .full w2 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 8#64) .full (w0 &&& 0xfffffffffffffffe#64) ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 16#64) .full w0 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 24#64) .full (BitVec.ofNat 64 nDel) ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 32#64) .full (BitVec.ofNat 64 bs.length) ∗
          X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
          X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
          Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 88#64) (cap - 88) ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ ctx) ∗ _) (X86.sepConj_elim_left _ _))
      (g_suffix_d4 hext hreal hdefMem hdefDel hSsoGrow hnd hbs64 hNewCapEven hNewCapGe24 hNewCapGt hNewNe hNewVa hdf (by omega)
        hAl hGe8 h264 hmemmove hdel hInv hSrcUninit (hspD4'.trans hspCF) hdfD4'
        (by rw [hrbxD4']; dsimp only [rbcf]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregsC1, hrbx])
        (by rw [hrbpD4']; dsimp only [rbcf]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregsC1, hrbp])
        (by rw [hr12D4']; dsimp only [rbcf]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregsC1, hr12])
        (by rw [hr13D4']; dsimp only [rbcf]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregsC1, hr13])
        (by rw [hr14D4']; dsimp only [rbcf]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregsC1, hr14])
        (by rw [hr15D4']; dsimp only [rbcf]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregsC1, hr15]))

private theorem g_copy_8f {cfg : RunCfg} {pl : LinkPlacement} {ctx heapMid heapPost : X86.SepProp}
    [X86.SepPersistent ctx] {block : BitVec 64 → Nat → X86.SepProp}
    {strPtr newPtr oldData pNew retAddr w0 w1 w2 : BitVec 64} {qNew : Dfrac}
    {bs newBytes : List (BitVec 8)} {nCopy nDel oldCap newCap memmoveStack memcpyStack delStack cap : Nat}
    {rb rb8f : X86Regs} {slice : List (BitVec 8)} {isLong : Bool} {srcMem : X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice gAtom pl slice = true)
    (hdefMem : pl.isUndefWeakTarget (.sym "memmove" false) = false)
    (hdefCpy : pl.isUndefWeakTarget (.sym "memcpy" false) = false)
    (hdefDel : pl.isUndefWeakTarget (.sym "_ZdlPvm" false) = false) (hSsoGrow : heapMid ⊢ heapPost)
    (hnd : nCopy + nDel ≤ bs.length) (hbs64 : bs.length < 2 ^ 64)
    (hNewCapEven : newCap % 2 = 0) (hNewCapGe24 : 24 ≤ newCap)
    (hNewCapGt : bs.length - nDel + newBytes.length < newCap) (hNewNe : newPtr ≠ 0#64)
    (hNewVa : newPtr.toNat + newCap ≤ X86.X86_USER_VA_LIMIT.toNat)
    (hdf : rb.rflags.df = false) (hcap : 96 + max memmoveStack (max memcpyStack delStack) ≤ cap)
    (hAl : X86.rspAligned16 (rb.readReg64 .rsp - 88#64)) (hGe8 : 8 ≤ (rb.readReg64 .rsp - 88#64).toNat)
    (h264 : cap ≤ 2 ^ 64)
    (hmemmove : ∀ (dst src : BitVec 64) (sliceBs : List (BitVec 8)),
      FnSpecAt cfg (pl.symAddr "memmove") ctx (memmoveUninitSpec dst src .full sliceBs memmoveStack))
    (hmemcpy : ∀ dst, FnSpecAt cfg (pl.symAddr "memcpy") ctx (memcpyUninitSpec dst pNew qNew newBytes memcpyStack))
    (hdel : ∀ oldPtr oc, 24 ≤ oc → oc % 2 = 0 →
      FnSpecAt cfg (pl.symAddr "_ZdlPvm") ctx (cxxDeleteBlockSpec heapMid heapPost block oldPtr oc delStack))
    (hInv : if isLong then 24 ≤ oldCap ∧ oldCap % 2 = 0 ∧ w0 = (BitVec.ofNat 64 oldCap ||| 1#64) ∧ w2 = oldData ∧ oldData ≠ 0#64
      else w0.truncate 8 = BitVec.ofNat 8 (bs.length * 2) ∧ bs.length ≤ 22)
    (hSrc : if isLong then
        srcMem = (X86.ptsTo oldData .full (bs ++ [0#8]) ∗
          X86.ptsToUninit (oldData + BitVec.ofNat 64 (bs.length + 1)) (oldCap - (bs.length + 1)) ∗ block oldData oldCap) ∧
        bs.length < oldCap ∧ oldData.toNat + oldCap ≤ X86.X86_USER_VA_LIMIT.toNat
      else srcMem = X86.emp ∧
        ∃ slack : List (BitVec 8), slack.length = 22 - bs.length ∧
          (X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full w2) =
          (X86.ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗ X86.ptsTo (strPtr + 1#64) .full bs ∗
           X86.ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
           X86.ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack))
    (hsp : rb8f.readReg64 .rsp = rb.readReg64 .rsp - 88#64) (hdf8f : rb8f.rflags.df = false)
    (hrax : rb8f.readReg64 .rax = newPtr) (hrbx : rb8f.readReg64 .rbx = strPtr)
    (hrbp : rb8f.readReg64 .rbp = BitVec.ofNat 64 newCap) (hr12 : rb8f.readReg64 .r12 = BitVec.ofNat 64 nCopy)
    (hr14 : rb8f.readReg64 .r14 = BitVec.ofNat 64 newBytes.length) (hr15 : rb8f.readReg64 .r15 = w0) :
    let out := bs.take nCopy ++ newBytes ++ bs.drop (nCopy + nDel)
    X86.Reaches cfg (pl.atomAddr gAtom.id + 0x8f#64)
      (X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rb8f ∗
        X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full w2 ∗
        srcMem ∗ X86.ptsToUninit newPtr newCap ∗ block newPtr newCap ∗ heapMid ∗ X86.ptsTo pNew qNew newBytes ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 88#64) 8 ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 8#64) .full (w0 &&& 0xfffffffffffffffe#64) ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 88#64 + 16#64) 8 ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 24#64) .full (BitVec.ofNat 64 nDel) ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 32#64) .full (BitVec.ofNat 64 bs.length) ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
        Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 88#64) (cap - 88) ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ ctx)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb',
        ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
        LibcxxStringAt block strPtr out ∗ X86.ptsTo pNew qNew newBytes ∗ heapPost) := by
  intro out
  have hlim : X86.X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl
  g_lea 0x8f, [0x4c#8, 0x8d#8, 0x6b#8, 0x01#8], .r13, .rbx, 1#64, strPtr, hrbx
  let rb93 := rb8f.writeReg64 .r13 (strPtr + 1#64)
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rb93 ∗ X86.ptsToUninit (rb.readReg64 .rsp - 88#64 + 16#64) 8 ∗ _)
    (k_store_u64_uninit (atom := gAtom) (off := 0x93) (bs := [0x4c#8, 0x89#8, 0x7c#8, 0x24#8, 0x10#8])
      (baseR := .rsp) (src := .r15) (disp := 16#64) (vb := rb.readReg64 .rsp - 88#64) (vs := w0) (rb := rb93)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by dsimp only [rb93]; rw [readReg64_writeReg64_ne _ (by decide), hsp])
      (by dsimp only [rb93]; rw [readReg64_writeReg64_ne _ (by decide), hr15]) ?_)
  refine k_test_r8_imm (atom := gAtom) (off := 0x98) (bs := [0x41#8, 0xf6#8, 0xc7#8, 0x01#8]) (r := .r15b) (imm := 1#64)
    (vr := w0.truncate 8) hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by exact readReg8_lo_eq .r15 rfl rfl (by dsimp only [rb93]; rw [readReg64_writeReg64_ne _ (by decide), hr15]))
    fun rb9c hregs9c _ hne9c hdf9c => ?_
  g_mov 0x9c, [0x49#8, 0x89#8, 0xc7#8], .r15, .rax, newPtr,
    (by rw [readReg64_of_regs_eq hregs9c]; dsimp only [rb93]; rw [readReg64_writeReg64_ne _ (by decide), hrax])
  let rb9f := rb9c.writeReg64 .r15 newPtr
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rb9f ∗ X86.ptsToU64 (strPtr + 16#64) .full w2 ∗ _)
    (k_mov_rm64 (atom := gAtom) (off := 0x9f) (bs := [0x48#8, 0x8b#8, 0x43#8, 0x10#8]) (dst := .rax) (baseR := .rbx)
      (disp := 16#64) (vb := strPtr) (v := w2) (rb := rb9f) (q := .full) hext hreal (by decide) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (by decide)
      (by dsimp only [rb9f]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregs9c]; dsimp only [rb93]; rw [readReg64_writeReg64_ne _ (by decide), hrbx]) ?_)
  let rba3 := rb9f.writeReg64 .rax w2
  refine X86.Reaches.mono_pre (by rw [BitVec.add_zero]; sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rba3 ∗ X86.ptsToUninit (rb.readReg64 .rsp - 88#64 + 0#64) 8 ∗ _)
    (k_store_u64_uninit (atom := gAtom) (off := 0xa3) (bs := [0x48#8, 0x89#8, 0x04#8, 0x24#8]) (baseR := .rsp) (src := .rax)
      (disp := 0#64) (vb := rb.readReg64 .rsp - 88#64) (vs := w2) (rb := rba3) hext hreal (by decide) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (by decide)
      (by dsimp only [rba3, rb9f]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
            readReg64_of_regs_eq hregs9c]; dsimp only [rb93]; rw [readReg64_writeReg64_ne _ (by decide), hsp])
      (readReg64_writeReg64_eq _ _ _) ?_)
  rw [BitVec.add_zero]
  have hcLong : (w0.truncate 8 &&& BitVec.truncate 8 1#64 != 0#8) = isLong := by
    cases isLong
    · rcases hInv with ⟨hw0, _⟩; rw [hw0, show BitVec.truncate 8 1#64 = 1#8 from rfl, sso_tag_byte_lsb]; rfl
    · rcases hInv with ⟨_, _, hw0, _, _⟩; rw [hw0, show BitVec.truncate 8 1#64 = 1#8 from rfl, long_capWord_byte0_lsb]; rfl
  let srcPtr := if isLong then w2 else strPtr + 1#64
  g_cmov 0xa7, [0x4c#8, 0x0f#8, 0x45#8, 0xe8#8], .ne, .r13, .rax, w2, isLong,
    (by dsimp only [rba3, rb9f]; rw [rflags_writeReg64, rflags_writeReg64, hne9c, hcLong]),
    (readReg64_writeReg64_eq _ _ _)
  let rbab := if isLong then rba3.writeReg64 .r13 w2 else rba3
  have hr13AB : rbab.readReg64 .r13 = srcPtr := by
    cases isLong
    · dsimp only [rbab, srcPtr, rba3, rb9f]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregs9c]; exact readReg64_writeReg64_eq _ _ _
    · dsimp only [rbab, srcPtr]; simp only [↓reduceIte]; exact readReg64_writeReg64_eq _ _ _
  have habOther : ∀ r, r ≠ .r13 → r ≠ .rax → r ≠ .r15 → rbab.readReg64 r = rb8f.readReg64 r := fun r h1 h2 h3 => by
    cases isLong <;> (dsimp only [rbab, rba3, rb9f]; simp only [Bool.false_eq_true, ↓reduceIte]; try rw [readReg64_writeReg64_ne _ h1.symm]) <;>
      (rw [readReg64_writeReg64_ne _ h2.symm, readReg64_writeReg64_ne _ h3.symm, readReg64_of_regs_eq hregs9c]
       dsimp only [rb93]; rw [readReg64_writeReg64_ne _ h1.symm])
  have hr15AB : rbab.readReg64 .r15 = newPtr := by
    cases isLong
    · dsimp only [rbab, rba3, rb9f]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
    · dsimp only [rbab, rba3, rb9f]; simp only [↓reduceIte]
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
  have hdfAB : rbab.rflags.df = false := by
    cases isLong <;> simp [rbab, rba3, rb9f, rflags_writeReg64, hdf9c, rb93, hdf8f]
  -- Split `newPtr` uninit into 4 pieces and `srcPtr` bytes into 3 pieces
  have houtLen : out.length = nCopy + newBytes.length + (bs.length - (nCopy + nDel)) := by
    simp only [out, List.length_append, List.length_take, List.length_drop]; omega
  have hNewSplit : X86.ptsToUninit newPtr newCap =
      (X86.ptsToUninit newPtr nCopy ∗ X86.ptsToUninit (newPtr + BitVec.ofNat 64 nCopy) newBytes.length ∗
       X86.ptsToUninit (newPtr + BitVec.ofNat 64 (nCopy + newBytes.length)) (bs.length - (nCopy + nDel)) ∗
       X86.ptsToUninit (newPtr + BitVec.ofNat 64 out.length) (newCap - out.length)) := by
    have hsum : newCap = nCopy + (newBytes.length + ((bs.length - (nCopy + nDel)) + (newCap - out.length))) := by omega
    conv => lhs; rw [hsum]
    rw [X86.ptsToUninit_add (by omega), X86.ptsToUninit_add (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
      X86.ptsToUninit_add (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, ← houtLen]
  rw [hNewSplit]
  have h24Uninit : (X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗
      X86.ptsToU64 (strPtr + 16#64) .full w2) ⊢ |==> X86.ptsToUninit strPtr 24 := by
    unfold X86.ptsToU64
    refine X86.Entails.trans (X86.sepConj_mono (X86.ptsTo_to_uninit strPtr _)
      (X86.sepConj_mono (X86.ptsTo_to_uninit (strPtr + 8#64) _) (X86.ptsTo_to_uninit (strPtr + 16#64) _))) ?_
    simp only [AsmCore.leBytes64, List.length_cons, List.length_nil]
    refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.bupd_sepConj _ _))
      (X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono ?_))
    rw [show strPtr + 16#64 = strPtr + 8#64 + 8#64 by bv_omega, ← X86.ptsToUninit_add (by omega), ← X86.ptsToUninit_add (by omega)]
    exact X86.Entails.rfl
  have hBsSplit : bs.length < 2 ^ 64 →
      X86.ptsTo srcPtr .full bs = (X86.ptsTo srcPtr .full (bs.take nCopy) ∗
        X86.ptsTo (srcPtr + BitVec.ofNat 64 nCopy) .full ((bs.drop nCopy).take nDel) ∗
        X86.ptsTo (srcPtr + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel))) := fun hlt64 => by
    conv => lhs; rw [list_split3 bs (a := nCopy) (b := nDel)]
    have hl1 : (bs.take nCopy).length = nCopy := by simp; omega
    have hl2 : ((bs.drop nCopy).take nDel).length = nDel := by simp; omega
    have hl12 : (bs.take nCopy ++ (bs.drop nCopy).take nDel).length = nCopy + nDel := by simp [hl1, hl2]
    rw [X86.ptsTo_append (by rw [hl12, List.length_drop]; omega), hl12,
      X86.ptsTo_append (by rw [hl1, hl2]; omega), hl1, X86.sepConj_assoc]
  have hSrcSplit : ∃ RestSrc : X86.SepProp,
      ((X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full w2 ∗ srcMem) =
       (X86.ptsTo srcPtr .full (bs.take nCopy) ∗ X86.ptsTo (srcPtr + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) ∗ RestSrc)) ∧
      ((X86.ptsTo srcPtr .full (bs.take nCopy) ∗ X86.ptsTo (srcPtr + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) ∗ RestSrc) ⊢
       |==> (X86.ptsToUninit strPtr 24 ∗ if isLong then X86.ptsToUninit oldData oldCap ∗ block oldData oldCap else X86.emp)) := by
    cases isLong
    · rcases hInv with ⟨_, hle22⟩; rcases hSrc with ⟨hEmp, slack, hslack, hSsoEq⟩; subst hEmp
      refine ⟨X86.ptsTo (srcPtr + BitVec.ofNat 64 nCopy) .full ((bs.drop nCopy).take nDel) ∗
          X86.ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
          X86.ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
          X86.ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack, ?_, ?_⟩
      · dsimp only [srcPtr]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [X86.sepConj_emp, hSsoEq]
        have hs := hBsSplit (by omega); dsimp only [srcPtr] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
        rw [hs]; sep_perm
      · dsimp only [srcPtr]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [X86.sepConj_emp]
        have hs := hBsSplit (by omega); dsimp only [srcPtr] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
        exact X86.Entails.trans (by rw [hSsoEq, hs]; sep_perm) h24Uninit
    · rcases hInv with ⟨_, _, _, hw2, _⟩; rcases hSrc with ⟨hSm, hltCap, hvaOld⟩; subst hSm
      refine ⟨X86.ptsTo (srcPtr + BitVec.ofNat 64 nCopy) .full ((bs.drop nCopy).take nDel) ∗
          X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full w2 ∗
          X86.ptsToU8 (oldData + BitVec.ofNat 64 bs.length) .full 0#8 ∗
          X86.ptsToUninit (oldData + BitVec.ofNat 64 (bs.length + 1)) (oldCap - (bs.length + 1)) ∗ block oldData oldCap, ?_, ?_⟩
      · dsimp only [srcPtr]; simp only [↓reduceIte]; rw [hw2]
        have hs := hBsSplit (by omega); dsimp only [srcPtr] at hs; simp only [↓reduceIte] at hs; rw [hw2] at hs
        rw [X86.ptsTo_append (by simp only [List.length_singleton]; omega), hs]; unfold X86.ptsToU8; sep_perm
      · dsimp only [srcPtr]; simp only [↓reduceIte]; rw [hw2]
        have hs := hBsSplit (by omega); dsimp only [srcPtr] at hs; simp only [↓reduceIte] at hs; rw [hw2] at hs
        have hOld : (X86.ptsTo oldData .full bs ∗ X86.ptsToU8 (oldData + BitVec.ofNat 64 bs.length) .full 0#8 ∗
            X86.ptsToUninit (oldData + BitVec.ofNat 64 (bs.length + 1)) (oldCap - (bs.length + 1))) ⊢ |==> X86.ptsToUninit oldData oldCap := by
          unfold X86.ptsToU8; rw [← X86.sepConj_assoc, ← X86.ptsTo_append (by simp only [List.length_singleton]; omega)]
          refine X86.Entails.trans (X86.sepConj_mono (X86.ptsTo_to_uninit oldData (bs ++ [0#8])) X86.Entails.rfl)
            (X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_))
          simp only [List.length_append, List.length_singleton]
          rw [← X86.ptsToUninit_add (by omega), show bs.length + 1 + (oldCap - (bs.length + 1)) = oldCap by omega]
          exact X86.Entails.rfl
        have h24' : (X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗
            X86.ptsToU64 (strPtr + 16#64) .full oldData) ⊢ |==> X86.ptsToUninit strPtr 24 := hw2 ▸ h24Uninit
        refine X86.Entails.trans (by rw [hs]; sep_perm :
            _ ⊢ (X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full oldData) ∗
              (X86.ptsTo oldData .full bs ∗ X86.ptsToU8 (oldData + BitVec.ofNat 64 bs.length) .full 0#8 ∗
               X86.ptsToUninit (oldData + BitVec.ofNat 64 (bs.length + 1)) (oldCap - (bs.length + 1))) ∗ block oldData oldCap) ?_
        exact X86.Entails.trans (X86.sepConj_mono h24' (X86.sepConj_mono hOld X86.Entails.rfl))
          (X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.bupd_frame_r _ _))
            (X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono (by sep_perm))))
  rcases hSrcSplit with ⟨RestSrc, hSrcEq, hSrcUninit⟩
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full w2 ∗ srcMem) ∗ _) ?_
  rw [hSrcEq]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rbab ∗ _) ?_
  refine k_test_rr (atom := gAtom) (off := 0xab) (bs := [0x4d#8, 0x85#8, 0xe4#8]) (r := .r12) (v := BitVec.ofNat 64 nCopy)
    hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by rw [habOther _ (by decide) (by decide) (by decide), hr12]) fun rbae hagAE => ?_
  rcases agreeExcept_af_all hagAE with ⟨hregsAE, _, _, hdfAE', hzfAE, _, _, _⟩
  dsimp only at hregsAE
  have hdfAE : rbae.rflags.df = false := hdfAE'.trans hdfAB
  let Rest2 := X86.ptsTo srcPtr .full (bs.take nCopy) ∗ RestSrc
  have hSrcUninit2 : (X86.ptsTo (srcPtr + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) ∗ Rest2) ⊢
      |==> (X86.ptsToUninit strPtr 24 ∗ if isLong then X86.ptsToUninit oldData oldCap ∗ block oldData oldCap else X86.emp) :=
    X86.Entails.trans (by dsimp only [Rest2]; sep_perm) hSrcUninit
  by_cases hcp0 : nCopy = 0
  · have heAE : evalCond .e rbae.rflags = true := by rw [evalCond, hzfAE, hcp0]; rfl
    g_jt 0xae, 0xbe, [0x74#8, 0x0e#8], .e, 0x0e#64, heAE
    have htk0 : bs.take nCopy = [] := by rw [hcp0]; rfl
    have hZeroP : X86.ptsTo newPtr .full (bs.take nCopy) = X86.emp := by rw [htk0, X86.ptsTo_nil]
    have hUn0 : X86.ptsToUninit newPtr nCopy = X86.emp := by rw [hcp0, X86.ptsToUninit_zero]
    rw [hUn0]
    refine X86.Reaches.mono_pre (X86.Entails.trans (by dsimp only [Rest2]; rw [hZeroP]; sep_perm :
        _ ⊢ (X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rbae ∗
          X86.ptsTo (srcPtr + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) ∗ Rest2 ∗
          X86.ptsTo newPtr .full (bs.take nCopy) ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 nCopy) newBytes.length ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 (nCopy + newBytes.length)) (bs.length - (nCopy + nDel)) ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 out.length) (newCap - out.length) ∗
          block newPtr newCap ∗ heapMid ∗ X86.ptsTo pNew qNew newBytes ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64) .full w2 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 8#64) .full (w0 &&& 0xfffffffffffffffe#64) ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 16#64) .full w0 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 24#64) .full (BitVec.ofNat 64 nDel) ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 32#64) .full (BitVec.ofNat 64 bs.length) ∗
          X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
          X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
          Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 88#64) (cap - 88) ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ ctx) ∗ _) (X86.sepConj_elim_left _ _))
      (g_copy_be (RestSrc := Rest2) hext hreal hdefMem hdefCpy hdefDel hSsoGrow hnd hbs64 hNewCapEven hNewCapGe24 hNewCapGt
        hNewNe hNewVa hdf hcap hAl hGe8 h264 hmemmove hmemcpy hdel hInv hSrcUninit2
        (by rw [readReg64_of_regs_eq hregsAE, habOther _ (by decide) (by decide) (by decide), hsp]) hdfAE
        (by rw [readReg64_of_regs_eq hregsAE, habOther _ (by decide) (by decide) (by decide), hrbx])
        (by rw [readReg64_of_regs_eq hregsAE, habOther _ (by decide) (by decide) (by decide), hrbp])
        (by rw [readReg64_of_regs_eq hregsAE, habOther _ (by decide) (by decide) (by decide), hr12])
        (by rw [readReg64_of_regs_eq hregsAE, hr13AB])
        (by rw [readReg64_of_regs_eq hregsAE, habOther _ (by decide) (by decide) (by decide), hr14])
        (by rw [readReg64_of_regs_eq hregsAE, hr15AB]))
  · have hneAE : evalCond .e rbae.rflags = false := by
      rw [evalCond, hzfAE]; dsimp only [computeLogicFlags]
      have hnz : BitVec.ofNat 64 nCopy ≠ 0#64 := by
        intro h; have h1 := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact hcp0 h1
      rw [show opSizeMask .Q64 = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
      exact beq_eq_false_iff_ne.mpr hnz
    g_jf 0xae, [0x74#8, 0x0e#8], .e, 0x0e#64, hneAE
    g_mov 0xb0, [0x4c#8, 0x89#8, 0xff#8], .rdi, .r15, newPtr, (by rw [readReg64_of_regs_eq hregsAE, hr15AB])
    g_mov 0xb3, [0x4c#8, 0x89#8, 0xee#8], .rsi, .r13, srcPtr,
      (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregsAE, hr13AB])
    g_mov 0xb6, [0x4c#8, 0x89#8, 0xe2#8], .rdx, .r12, (BitVec.ofNat 64 nCopy),
      (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregsAE,
            habOther _ (by decide) (by decide) (by decide), hr12])
    let rbb9 := ((rbae.writeReg64 .rdi newPtr).writeReg64 .rsi srcPtr).writeReg64 .rdx (BitVec.ofNat 64 nCopy)
    have hspB9 : rbb9.readReg64 .rsp = rb.readReg64 .rsp - 88#64 := by
      dsimp only [rbb9]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregsAE, habOther _ (by decide) (by decide) (by decide), hsp]
    have hdfB9 : rbb9.rflags.df = false := by dsimp only [rbb9]; rw [rflags_writeReg64, rflags_writeReg64, rflags_writeReg64, hdfAE]
    have htkLen : (bs.take nCopy).length = nCopy := by simp; omega
    refine X86.Reaches.mono_pre ?_
      (call_rel32_any (atom := gAtom) (off := 0xb9) (sym := "memmove") (weak := false)
        (calleeSpec := memmoveUninitSpec newPtr srcPtr .full (bs.take nCopy) memmoveStack) (rb := rbb9) (cap := cap - 88)
        (F := X86.ptsTo (srcPtr + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) ∗ RestSrc ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 nCopy) newBytes.length ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 (nCopy + newBytes.length)) (bs.length - (nCopy + nDel)) ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 out.length) (newCap - out.length) ∗
          block newPtr newCap ∗ heapMid ∗ X86.ptsTo pNew qNew newBytes ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64) .full w2 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 8#64) .full (w0 &&& 0xfffffffffffffffe#64) ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 16#64) .full w0 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 24#64) .full (BitVec.ofNat 64 nDel) ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 32#64) .full (BitVec.ofNat 64 bs.length) ∗
          X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
          X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
          Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.retSlot (rb.readReg64 .rsp) retAddr)
        hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) hdefMem rfl rfl rfl
        (by rw [hspB9]; exact hAl) (by rw [hspB9]; exact hGe8) hdfB9
        (by dsimp only [memmoveUninitSpec]; omega) (hmemmove _ _ _)
        fun rbbe hspBE' hdfBE' hrbxBE' hrbpBE' hr12BE' hr13BE' hr14BE' hr15BE' => ?_)
    · dsimp only [memmoveUninitSpec]; rw [hspB9, htkLen]
      have ha : (readCallConvArgs sysv6Cc rbb9).take 3 = [.int .w64 newPtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 nCopy)] := by
        change [Val.int .w64 (rbb9.readReg64 .rdi), Val.int .w64 (rbb9.readReg64 .rsi), Val.int .w64 (rbb9.readReg64 .rdx)] = _
        dsimp only [rbb9]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq,
          readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq, readReg64_writeReg64_eq]
      rw [ha]; exact X86.Entails.trans (by sep_perm)
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left rfl X86.Entails.rfl))))))
    dsimp only [memmoveUninitSpec]; rw [hspB9]
    refine X86.Reaches.mono_pre (X86.Entails.trans (by dsimp only [Rest2]; sep_perm :
        _ ⊢ (X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rbbe ∗
          X86.ptsTo (srcPtr + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) ∗ Rest2 ∗
          X86.ptsTo newPtr .full (bs.take nCopy) ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 nCopy) newBytes.length ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 (nCopy + newBytes.length)) (bs.length - (nCopy + nDel)) ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 out.length) (newCap - out.length) ∗
          block newPtr newCap ∗ heapMid ∗ X86.ptsTo pNew qNew newBytes ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64) .full w2 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 8#64) .full (w0 &&& 0xfffffffffffffffe#64) ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 16#64) .full w0 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 24#64) .full (BitVec.ofNat 64 nDel) ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 32#64) .full (BitVec.ofNat 64 bs.length) ∗
          X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
          X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
          Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 88#64) (cap - 88) ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ ctx) ∗ _) (X86.sepConj_elim_left _ _))
      (g_copy_be (RestSrc := Rest2) hext hreal hdefMem hdefCpy hdefDel hSsoGrow hnd hbs64 hNewCapEven hNewCapGe24 hNewCapGt
        hNewNe hNewVa hdf hcap hAl hGe8 h264 hmemmove hmemcpy hdel hInv hSrcUninit2 (hspBE'.trans hspB9) hdfBE'
        (by rw [hrbxBE']; dsimp only [rbb9]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregsAE, habOther _ (by decide) (by decide) (by decide), hrbx])
        (by rw [hrbpBE']; dsimp only [rbb9]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregsAE, habOther _ (by decide) (by decide) (by decide), hrbp])
        (by rw [hr12BE']; dsimp only [rbb9]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregsAE, habOther _ (by decide) (by decide) (by decide), hr12])
        (by rw [hr13BE']; dsimp only [rbb9]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregsAE, hr13AB])
        (by rw [hr14BE']; dsimp only [rbb9]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregsAE, habOther _ (by decide) (by decide) (by decide), hr14])
        (by rw [hr15BE']; dsimp only [rbb9]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregsAE, hr15AB]))

/-! ## 4. Entry (`0x00..0x8f`) & Public Theorem -/

private theorem g_entry_4f {cfg : RunCfg} {pl : LinkPlacement} {ctx heapPre heapMid heapPost : X86.SepProp}
    [X86.SepPersistent ctx] {block : BitVec 64 → Nat → X86.SepProp}
    {strPtr oldData pNew retAddr w0 w1 w2 : BitVec 64} {qNew : Dfrac}
    {bs newBytes : List (BitVec 8)} {oldCapArg deltaCap nCopy nDel oldCap curCap newStack memmoveStack memcpyStack delStack cap : Nat}
    {rb rb4f : X86Regs} {slice : List (BitVec 8)} {isLong : Bool} {srcMem : X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice gAtom pl slice = true)
    (hdefNew : pl.isUndefWeakTarget (.sym "_Znwm" false) = false)
    (hdefMem : pl.isUndefWeakTarget (.sym "memmove" false) = false)
    (hdefCpy : pl.isUndefWeakTarget (.sym "memcpy" false) = false)
    (hdefDel : pl.isUndefWeakTarget (.sym "_ZdlPvm" false) = false) (hSsoGrow : heapMid ⊢ heapPost)
    (hreq : oldCapArg + deltaCap ≤ 0x7ffffffffffffff3) (hnd : nCopy + nDel ≤ bs.length) (hbs64 : bs.length < 2 ^ 64)
    (hnewLen : bs.length - nDel + newBytes.length ≤ oldCapArg + deltaCap)
    (hcurGe : 22 ≤ curCap) (hcurLe : curCap ≤ 0x7ffffffffffffff3)
    (hdf : rb.rflags.df = false) (hcap : 96 + max newStack (max memmoveStack (max memcpyStack delStack)) ≤ cap)
    (hAl : X86.rspAligned16 (rb.readReg64 .rsp - 88#64)) (hGe8 : 8 ≤ (rb.readReg64 .rsp - 88#64).toNat)
    (h264 : cap ≤ 2 ^ 64)
    (hnew : ∀ cc, 22 ≤ cc → cc ≤ 0x7ffffffffffffff3 →
      FnSpecAt cfg (pl.symAddr "_Znwm") ctx (cxxNewBlockSpec heapPre heapMid block (growByAndReplaceCap cc (oldCapArg + deltaCap)) newStack))
    (hmemmove : ∀ (dst src : BitVec 64) (sliceBs : List (BitVec 8)),
      FnSpecAt cfg (pl.symAddr "memmove") ctx (memmoveUninitSpec dst src .full sliceBs memmoveStack))
    (hmemcpy : ∀ dst, FnSpecAt cfg (pl.symAddr "memcpy") ctx (memcpyUninitSpec dst pNew qNew newBytes memcpyStack))
    (hdel : ∀ oldPtr oc, 24 ≤ oc → oc % 2 = 0 →
      FnSpecAt cfg (pl.symAddr "_ZdlPvm") ctx (cxxDeleteBlockSpec heapMid heapPost block oldPtr oc delStack))
    (hInv : if isLong then 24 ≤ oldCap ∧ oldCap % 2 = 0 ∧ w0 = (BitVec.ofNat 64 oldCap ||| 1#64) ∧ w2 = oldData ∧ oldData ≠ 0#64
      else w0.truncate 8 = BitVec.ofNat 8 (bs.length * 2) ∧ bs.length ≤ 22)
    (hSrc : if isLong then
        srcMem = (X86.ptsTo oldData .full (bs ++ [0#8]) ∗
          X86.ptsToUninit (oldData + BitVec.ofNat 64 (bs.length + 1)) (oldCap - (bs.length + 1)) ∗ block oldData oldCap) ∧
        bs.length < oldCap ∧ oldData.toNat + oldCap ≤ X86.X86_USER_VA_LIMIT.toNat
      else srcMem = X86.emp ∧
        ∃ slack : List (BitVec 8), slack.length = 22 - bs.length ∧
          (X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full w2) =
          (X86.ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗ X86.ptsTo (strPtr + 1#64) .full bs ∗
           X86.ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
           X86.ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack))
    (hsp : rb4f.readReg64 .rsp = rb.readReg64 .rsp - 88#64) (hdf4f : rb4f.rflags.df = false)
    (hrbx : rb4f.readReg64 .rbx = strPtr) (hrcx : rb4f.readReg64 .rcx = BitVec.ofNat 64 curCap)
    (hrsi : rb4f.readReg64 .rsi = BitVec.ofNat 64 (oldCapArg + deltaCap))
    (hr12 : rb4f.readReg64 .r12 = BitVec.ofNat 64 nCopy)
    (hr14 : rb4f.readReg64 .r14 = BitVec.ofNat 64 newBytes.length)
    (hr15 : rb4f.readReg64 .r15 = w0) :
    let out := bs.take nCopy ++ newBytes ++ bs.drop (nCopy + nDel)
    X86.Reaches cfg (pl.atomAddr gAtom.id + 0x4f#64)
      (X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rb4f ∗
        X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full w2 ∗
        srcMem ∗ heapPre ∗ X86.ptsTo pNew qNew newBytes ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 88#64) 8 ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 8#64) .full (w0 &&& 0xfffffffffffffffe#64) ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 88#64 + 16#64) 8 ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 24#64) .full (BitVec.ofNat 64 nDel) ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 32#64) .full (BitVec.ofNat 64 bs.length) ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
        Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 88#64) (cap - 88) ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ ctx)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb',
        ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
        LibcxxStringAt block strPtr out ∗ X86.ptsTo pNew qNew newBytes ∗ heapPost) := by
  intro out
  refine g_grow_cap_4f hext hreal hcurLe hreq hrcx hrsi fun rb87 hrbp87 hreg87 hdf87 => ?_
  let newCap := growByAndReplaceCap curCap (oldCapArg + deltaCap)
  g_mov 0x87, [0x48#8, 0x89#8, 0xef#8], .rdi, .rbp, (BitVec.ofNat 64 newCap), hrbp87
  let rb8a := rb87.writeReg64 .rdi (BitVec.ofNat 64 newCap)
  have hsp8a : rb8a.readReg64 .rsp = rb.readReg64 .rsp - 88#64 := by
    dsimp only [rb8a]; rw [readReg64_writeReg64_ne _ (by decide), hreg87 _ (by decide) (by decide) (by decide) (by decide), hsp]
  have hdf8a : rb8a.rflags.df = false := by dsimp only [rb8a]; rw [rflags_writeReg64, hdf87, hdf4f]
  refine X86.Reaches.mono_pre ?_
    (call_rel32_any (atom := gAtom) (off := 0x8a) (sym := "_Znwm") (weak := false)
      (calleeSpec := cxxNewBlockSpec heapPre heapMid block newCap newStack) (rb := rb8a) (cap := cap - 88)
      (F := X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full w2 ∗
        srcMem ∗ X86.ptsTo pNew qNew newBytes ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 88#64) 8 ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 8#64) .full (w0 &&& 0xfffffffffffffffe#64) ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 88#64 + 16#64) 8 ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 24#64) .full (BitVec.ofNat 64 nDel) ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 32#64) .full (BitVec.ofNat 64 bs.length) ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
        Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.retSlot (rb.readReg64 .rsp) retAddr)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) hdefNew rfl rfl rfl
      (by rw [hsp8a]; exact hAl) (by rw [hsp8a]; exact hGe8) hdf8a
      (by dsimp only [cxxNewBlockSpec]; omega) (hnew curCap hcurGe hcurLe)
      fun rb8f hsp8f' hdf8f' hrbx8f' hrbp8f' hr12_8f' _ hr14_8f' hr15_8f' => ?_)
  · dsimp only [cxxNewBlockSpec]; rw [hsp8a]
    have ha : (readCallConvArgs sysv6Cc rb8a).take 1 = [.int .w64 (BitVec.ofNat 64 newCap)] := by
      change [Val.int .w64 (rb8a.readReg64 .rdi)] = _; dsimp only [rb8a]; rw [readReg64_writeReg64_eq]
    rw [ha]; exact X86.Entails.trans (by sep_perm)
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left rfl X86.Entails.rfl))))))
  dsimp only [cxxNewBlockSpec]; rw [hsp8a]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (∃ₛ newPtr, ⌜readCallConvRets sysv6Cc rb8f = [.int .w64 newPtr] ∧ newPtr ≠ 0#64 ∧
        newPtr.toNat + newCap ≤ X86.X86_USER_VA_LIMIT.toNat⌝ ∗
        X86.ptsToUninit newPtr newCap ∗ block newPtr newCap ∗ heapMid) ∗ _) ?_
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun newPtr => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ⌜readCallConvRets sysv6Cc rb8f = [.int .w64 newPtr] ∧ newPtr ≠ 0#64 ∧
        newPtr.toNat + newCap ≤ X86.X86_USER_VA_LIMIT.toNat⌝ ∗ _)
    (X86.reaches_pure_elim fun ⟨hRetNew, hNewNe, hNewVa⟩ => ?_)
  have hrax8f : rb8f.readReg64 .rax = newPtr := by
    have h1 : readCallConvRets sysv6Cc rb8f = [.int .w64 (rb8f.readReg64 .rax)] := rfl
    rw [h1] at hRetNew; injection hRetNew with h2; injection h2
  have hNewGt : bs.length - nDel + newBytes.length < newCap :=
    Nat.lt_of_le_of_lt hnewLen (growByAndReplaceCap_gt_req curCap (oldCapArg + deltaCap))
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rb8f ∗
        X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full w2 ∗
        srcMem ∗ X86.ptsToUninit newPtr newCap ∗ block newPtr newCap ∗ heapMid ∗ X86.ptsTo pNew qNew newBytes ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 88#64) 8 ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 8#64) .full (w0 &&& 0xfffffffffffffffe#64) ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 88#64 + 16#64) 8 ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 24#64) .full (BitVec.ofNat 64 nDel) ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 32#64) .full (BitVec.ofNat 64 bs.length) ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
        Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 88#64) (cap - 88) ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ ctx) ∗ _) (X86.sepConj_elim_left _ _))
    (g_copy_8f hext hreal hdefMem hdefCpy hdefDel hSsoGrow hnd hbs64 (growByAndReplaceCap_even _ _) (growByAndReplaceCap_ge_24 hcurGe)
      hNewGt hNewNe hNewVa hdf (by omega) hAl hGe8 h264 hmemmove hmemcpy hdel hInv hSrc (hsp8f'.trans hsp8a) hdf8f' hrax8f
      (by rw [hrbx8f']; dsimp only [rb8a]; rw [readReg64_writeReg64_ne _ (by decide), hreg87 _ (by decide) (by decide) (by decide) (by decide), hrbx])
      (by rw [hrbp8f']; dsimp only [rb8a]; rw [readReg64_writeReg64_ne _ (by decide), hrbp87])
      (by rw [hr12_8f']; dsimp only [rb8a]; rw [readReg64_writeReg64_ne _ (by decide), hreg87 _ (by decide) (by decide) (by decide) (by decide), hr12])
      (by rw [hr14_8f']; dsimp only [rb8a]; rw [readReg64_writeReg64_ne _ (by decide), hreg87 _ (by decide) (by decide) (by decide) (by decide), hr14])
      (by rw [hr15_8f']; dsimp only [rb8a]; rw [readReg64_writeReg64_ne _ (by decide), hreg87 _ (by decide) (by decide) (by decide) (by decide), hr15]))

private theorem g_entry_30 {cfg : RunCfg} {pl : LinkPlacement} {ctx heapPre heapMid heapPost : X86.SepProp}
    [X86.SepPersistent ctx] {block : BitVec 64 → Nat → X86.SepProp}
    {strPtr oldData pNew retAddr w0 w1 w2 : BitVec 64} {qNew : Dfrac}
    {bs newBytes : List (BitVec 8)} {oldCapArg deltaCap nCopy nDel oldCap curCap newStack memmoveStack memcpyStack delStack cap : Nat}
    {rb rb30 : X86Regs} {slice : List (BitVec 8)} {isLong : Bool} {srcMem : X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice gAtom pl slice = true)
    (hdefNew : pl.isUndefWeakTarget (.sym "_Znwm" false) = false)
    (hdefMem : pl.isUndefWeakTarget (.sym "memmove" false) = false)
    (hdefCpy : pl.isUndefWeakTarget (.sym "memcpy" false) = false)
    (hdefDel : pl.isUndefWeakTarget (.sym "_ZdlPvm" false) = false) (hSsoGrow : heapMid ⊢ heapPost)
    (hreq : oldCapArg + deltaCap ≤ 0x7ffffffffffffff3) (hnd : nCopy + nDel ≤ bs.length) (hbs64 : bs.length < 2 ^ 64)
    (hnewLen : bs.length - nDel + newBytes.length ≤ oldCapArg + deltaCap)
    (hcurGe : 22 ≤ curCap) (hcurLe : curCap ≤ 0x7ffffffffffffff3)
    (hcurEq : curCap = if isLong then oldCap - 1 else 22)
    (hdf : rb.rflags.df = false) (hcap : 96 + max newStack (max memmoveStack (max memcpyStack delStack)) ≤ cap)
    (hAl : X86.rspAligned16 (rb.readReg64 .rsp - 88#64)) (hGe8 : 8 ≤ (rb.readReg64 .rsp - 88#64).toNat)
    (h264 : cap ≤ 2 ^ 64)
    (hnew : ∀ cc, 22 ≤ cc → cc ≤ 0x7ffffffffffffff3 →
      FnSpecAt cfg (pl.symAddr "_Znwm") ctx (cxxNewBlockSpec heapPre heapMid block (growByAndReplaceCap cc (oldCapArg + deltaCap)) newStack))
    (hmemmove : ∀ (dst src : BitVec 64) (sliceBs : List (BitVec 8)),
      FnSpecAt cfg (pl.symAddr "memmove") ctx (memmoveUninitSpec dst src .full sliceBs memmoveStack))
    (hmemcpy : ∀ dst, FnSpecAt cfg (pl.symAddr "memcpy") ctx (memcpyUninitSpec dst pNew qNew newBytes memcpyStack))
    (hdel : ∀ oldPtr oc, 24 ≤ oc → oc % 2 = 0 →
      FnSpecAt cfg (pl.symAddr "_ZdlPvm") ctx (cxxDeleteBlockSpec heapMid heapPost block oldPtr oc delStack))
    (hInv : if isLong then 24 ≤ oldCap ∧ oldCap % 2 = 0 ∧ w0 = (BitVec.ofNat 64 oldCap ||| 1#64) ∧ w2 = oldData ∧ oldData ≠ 0#64
      else w0.truncate 8 = BitVec.ofNat 8 (bs.length * 2) ∧ bs.length ≤ 22)
    (hSrc : if isLong then
        srcMem = (X86.ptsTo oldData .full (bs ++ [0#8]) ∗
          X86.ptsToUninit (oldData + BitVec.ofNat 64 (bs.length + 1)) (oldCap - (bs.length + 1)) ∗ block oldData oldCap) ∧
        bs.length < oldCap ∧ oldData.toNat + oldCap ≤ X86.X86_USER_VA_LIMIT.toNat
      else srcMem = X86.emp ∧
        ∃ slack : List (BitVec 8), slack.length = 22 - bs.length ∧
          (X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full w2) =
          (X86.ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗ X86.ptsTo (strPtr + 1#64) .full bs ∗
           X86.ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
           X86.ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack))
    (hsp : rb30.readReg64 .rsp = rb.readReg64 .rsp - 88#64) (hdf30 : rb30.rflags.df = false)
    (hrdi : rb30.readReg64 .rdi = strPtr) (hrbx : rb30.readReg64 .rbx = strPtr)
    (hrsi : rb30.readReg64 .rsi = BitVec.ofNat 64 (oldCapArg + deltaCap))
    (hr12 : rb30.readReg64 .r12 = BitVec.ofNat 64 nCopy)
    (hr14 : rb30.readReg64 .r14 = BitVec.ofNat 64 newBytes.length) :
    let out := bs.take nCopy ++ newBytes ++ bs.drop (nCopy + nDel)
    X86.Reaches cfg (pl.atomAddr gAtom.id + 0x30#64)
      (X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rb30 ∗
        X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full w2 ∗
        srcMem ∗ heapPre ∗ X86.ptsTo pNew qNew newBytes ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 88#64) 8 ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 88#64 + 8#64) 8 ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 88#64 + 16#64) 8 ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 24#64) .full (BitVec.ofNat 64 nDel) ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 32#64) .full (BitVec.ofNat 64 bs.length) ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
        Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 88#64) (cap - 88) ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ ctx)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb',
        ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
        LibcxxStringAt block strPtr out ∗ X86.ptsTo pNew qNew newBytes ∗ heapPost) := by
  intro out
  refine k_mov_rm64_0 (atom := gAtom) (off := 0x30) (bs := [0x4c#8, 0x8b#8, 0x3f#8]) (dst := .r15) (baseR := .rdi)
    (vb := strPtr) (v := w0) (q := .full) hext hreal (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) hrdi ?_
  g_mov 0x33, [0x4c#8, 0x89#8, 0xf8#8], .rax, .r15, w0, (readReg64_writeReg64_eq _ _ _)
  refine k_and_ri64 (atom := gAtom) (off := 0x36) (bs := [0x48#8, 0x83#8, 0xe0#8, 0xfe#8]) (dst := .rax)
    (imm := 0xfffffffffffffffe#64) (vd := w0) hext hreal (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (readReg64_writeReg64_eq _ _ _) fun rb3a hregs3a hdf3a => ?_
  let w0m := w0 &&& 0xfffffffffffffffe#64
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rb3a ∗ X86.ptsToUninit (rb.readReg64 .rsp - 88#64 + 8#64) 8 ∗ _)
    (k_store_u64_uninit (atom := gAtom) (off := 0x3a) (bs := [0x48#8, 0x89#8, 0x44#8, 0x24#8, 0x08#8])
      (baseR := .rsp) (src := .rax) (disp := 8#64) (vb := rb.readReg64 .rsp - 88#64) (vs := w0m) (rb := rb3a)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by rw [readReg64_of_regs_eq hregs3a, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
            readReg64_writeReg64_ne _ (by decide), hsp])
      (by rw [readReg64_of_regs_eq hregs3a, readReg64_writeReg64_eq]) ?_)
  refine k_add_ri64 (atom := gAtom) (off := 0x3f) (bs := [0x48#8, 0x83#8, 0xc0#8, 0xff#8]) (r := .rax)
    (imm := 0xffffffffffffffff#64) (vr := w0m) hext hreal (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by rw [readReg64_of_regs_eq hregs3a, readReg64_writeReg64_eq]) ?_
  let rb43 : X86Regs := { rb3a.writeReg64 .rax (w0m + 0xffffffffffffffff#64) with
    rflags := (computeAdd .Q64 w0m 0xffffffffffffffff#64 false rb3a.rflags.df).2 }
  refine X86.Reaches.mono_pre (by rw [ptsToU64_split_byte0 strPtr .full w0, BitVec.add_zero]; sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rb43 ∗ X86.ptsToU8 (strPtr + 0#64) .full (w0.truncate 8) ∗ _)
    (k_test_m8_imm (atom := gAtom) (off := 0x43) (bs := [0xf6#8, 0x07#8, 0x01#8]) (baseR := .rdi) (disp := 0#64)
      (imm := 1#64) (vb := strPtr) (b := w0.truncate 8) (rb := rb43) (q := .full) hext hreal (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by dsimp only [rb43]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregs3a,
            readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdi])
      fun rb46 hregs46 _ hne46 hdf46 => ?_)
  rw [BitVec.add_zero]
  refine X86.Reaches.mono_pre (by rw [ptsToU64_split_byte0 strPtr .full w0]; sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rb46 ∗ X86.ptsToU64 strPtr .full w0 ∗ _) ?_
  refine k_mov_ri32 (atom := gAtom) (off := 0x46) (bs := [0xb9#8, 0x16#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rcx) (imm := 22#64)
    hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) ?_
  have h22 : (BitVec.truncate 32 22#64).zeroExtend 64 = 22#64 := by decide
  have hwr46 : rb46.writeReg32 .rcx (BitVec.truncate 32 22#64) = rb46.writeReg64 .rcx 22#64 := by
    unfold X86Regs.writeReg32 X86Regs.writeReg64; rw [h22]
  rw [hwr46]
  have h46Other : ∀ r, r ≠ .rax → r ≠ .r15 → rb46.readReg64 r = rb30.readReg64 r := fun r h1 h2 => by
    rw [readReg64_of_regs_eq hregs46]; dsimp only [rb43]
    rw [readReg64_mk_flags, readReg64_writeReg64_ne _ h1.symm, readReg64_of_regs_eq hregs3a,
      readReg64_writeReg64_ne _ h1.symm, readReg64_writeReg64_ne _ h1.symm, readReg64_writeReg64_ne _ h2.symm]
  have hr15_46 : rb46.readReg64 .r15 = w0 := by
    rw [readReg64_of_regs_eq hregs46]; dsimp only [rb43]
    rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregs3a,
      readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
  have hdf46' : rb46.rflags.df = false := by
    rw [hdf46]; dsimp only [rb43]; rw [computeAdd_df, hdf3a, rflags_writeReg64, rflags_writeReg64, hdf30]
  have hrax46 : (rb46.writeReg64 .rcx 22#64).readReg64 .rax = w0m + 0xffffffffffffffff#64 := by
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregs46]; dsimp only [rb43]; rw [readReg64_mk_flags, readReg64_writeReg64_eq]
  cases isLong
  · rcases hInv with ⟨hw0, hle22⟩
    have hcF : (w0.truncate 8 &&& BitVec.truncate 8 1#64 != 0#8) = false := by
      rw [hw0, show BitVec.truncate 8 1#64 = 1#8 from rfl, sso_tag_byte_lsb]; rfl
    g_cmov 0x4b, [0x48#8, 0x0f#8, 0x45#8, 0xc8#8], .ne, .rcx, .rax, (w0m + 0xffffffffffffffff#64), false,
      (by rw [rflags_writeReg64, hne46, hcF]), hrax46
    simp only [Bool.false_eq_true, ↓reduceIte] at hcurEq ⊢
    refine X86.Reaches.mono_pre (by dsimp only [w0m]; sep_perm)
      (g_entry_4f (isLong := false) (rb4f := rb46.writeReg64 .rcx 22#64) hext hreal hdefNew hdefMem hdefCpy hdefDel hSsoGrow hreq hnd hbs64 hnewLen hcurGe hcurLe hdf hcap
        hAl hGe8 h264 hnew hmemmove hmemcpy hdel ⟨hw0, hle22⟩ hSrc
        (by rw [readReg64_writeReg64_ne _ (by decide), h46Other _ (by decide) (by decide), hsp])
        (by rw [rflags_writeReg64, hdf46'])
        (by rw [readReg64_writeReg64_ne _ (by decide), h46Other _ (by decide) (by decide), hrbx])
        (by subst hcurEq; exact readReg64_writeReg64_eq _ _ _)
        (by rw [readReg64_writeReg64_ne _ (by decide), h46Other _ (by decide) (by decide), hrsi])
        (by rw [readReg64_writeReg64_ne _ (by decide), h46Other _ (by decide) (by decide), hr12])
        (by rw [readReg64_writeReg64_ne _ (by decide), h46Other _ (by decide) (by decide), hr14])
        (by rw [readReg64_writeReg64_ne _ (by decide), hr15_46]))
  · rcases hInv with ⟨h24, heven, hw0, hw2, hdne⟩
    have hcT : (w0.truncate 8 &&& BitVec.truncate 8 1#64 != 0#8) = true := by
      rw [hw0, show BitVec.truncate 8 1#64 = 1#8 from rfl, long_capWord_byte0_lsb]; rfl
    g_cmov 0x4b, [0x48#8, 0x0f#8, 0x45#8, 0xc8#8], .ne, .rcx, .rax, (w0m + 0xffffffffffffffff#64), true,
      (by rw [rflags_writeReg64, hne46, hcT]), hrax46
    simp only [↓reduceIte] at hcurEq ⊢
    refine X86.Reaches.mono_pre (by dsimp only [w0m]; sep_perm)
      (g_entry_4f (isLong := true) (rb4f := (rb46.writeReg64 .rcx 22#64).writeReg64 .rcx (w0m + 0xffffffffffffffff#64)) hext hreal hdefNew hdefMem hdefCpy hdefDel hSsoGrow hreq hnd hbs64 hnewLen hcurGe hcurLe hdf hcap
        hAl hGe8 h264 hnew hmemmove hmemcpy hdel ⟨h24, heven, hw0, hw2, hdne⟩ hSrc
        (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), h46Other _ (by decide) (by decide), hsp])
        (by rw [rflags_writeReg64, rflags_writeReg64, hdf46'])
        (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), h46Other _ (by decide) (by decide), hrbx])
        (by rw [readReg64_writeReg64_eq]; dsimp only [w0m]; rw [hw0, long_capWord_mask heven, bv64_add_neg1 (by omega) (by omega), ← hcurEq])
        (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), h46Other _ (by decide) (by decide), hrsi])
        (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), h46Other _ (by decide) (by decide), hr12])
        (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), h46Other _ (by decide) (by decide), hr14])
        (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hr15_46]))

/-- Full SysV x86-64 proof of `basic_string<char>::__grow_by_and_replace`. -/
theorem libcxx_string_grow_by_and_replace_ok {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] (heapPre heapMid heapPost : X86.SepProp)
    (block : BitVec 64 → Nat → X86.SepProp) (strPtr : BitVec 64) (bs : List (BitVec 8))
    (oldCapArg deltaCap nCopy nDel : Nat) (pNew : BitVec 64) (qNew : Dfrac) (newBytes : List (BitVec 8))
    (newStack memmoveStack memcpyStack delStack : Nat)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl)
    (hdefNew : pl.isUndefWeakTarget (.sym "_Znwm" false) = false)
    (hdefMem : pl.isUndefWeakTarget (.sym "memmove" false) = false)
    (hdefCpy : pl.isUndefWeakTarget (.sym "memcpy" false) = false)
    (hdefDel : pl.isUndefWeakTarget (.sym "_ZdlPvm" false) = false)
    (hSsoGrow : heapMid ⊢ heapPost)
    (hnew : ∀ cc, 22 ≤ cc → cc ≤ 0x7ffffffffffffff3 →
      FnSpecAt cfg (pl.symAddr "_Znwm") ctx (cxxNewBlockSpec heapPre heapMid block (growByAndReplaceCap cc (oldCapArg + deltaCap)) newStack))
    (hmemmove : ∀ (dst src : BitVec 64) (sliceBs : List (BitVec 8)),
      FnSpecAt cfg (pl.symAddr "memmove") ctx (memmoveUninitSpec dst src .full sliceBs memmoveStack))
    (hmemcpy : ∀ dst, FnSpecAt cfg (pl.symAddr "memcpy") ctx (memcpyUninitSpec dst pNew qNew newBytes memcpyStack))
    (hdel : ∀ oldPtr oc, 24 ≤ oc → oc % 2 = 0 →
      FnSpecAt cfg (pl.symAddr "_ZdlPvm") ctx (cxxDeleteBlockSpec heapMid heapPost block oldPtr oc delStack)) :
    LibcxxGrowByAndReplaceOk cfg (pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id) ctx
      heapPre heapPost block strPtr bs oldCapArg deltaCap nCopy nDel pNew qNew newBytes
      (96 + max newStack (max memmoveStack (max memcpyStack delStack))) := by
  intro rb retAddr cap hsp hdf hcap hrdi hrsi hrdx hrcx hr8 hr9 hreq hnd hnewLen
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  have hdup : ctx ⊢ (CodeAtomLoaded gAtom pl ∗ ctx) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hcode)
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  refine X86.Reaches.mono_pre (by sep_perm)
    (prologue6_sub_step (atom := gAtom) (loc := 40) (locByte := 0x28#8) (rb := rb) (cap := cap)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by omega) hsp
      fun rb0e hregs0e hdf0e hAl hGe8 h264 => ?_)
  have h48_40 : (48 : Nat) + 40 = 88 := rfl; rw [h48_40] at hAl hGe8 ⊢
  have hsp0e : rb0e.readReg64 .rsp = rb.readReg64 .rsp - 88#64 := by
    rw [readReg64_of_regs_eq hregs0e, readReg64_writeReg64_eq]
  have hreg0e : ∀ r, r ≠ .rsp → rb0e.readReg64 r = rb.readReg64 r := fun r hr => by
    rw [readReg64_of_regs_eq hregs0e, readReg64_writeReg64_ne _ hr.symm]
  have hLoc40 : X86.ptsToUninit (rb.readReg64 .rsp - 88#64) 40 =
      (X86.ptsToUninit (rb.readReg64 .rsp - 88#64) 8 ∗ X86.ptsToUninit (rb.readReg64 .rsp - 88#64 + 8#64) 8 ∗
       X86.ptsToUninit (rb.readReg64 .rsp - 88#64 + 16#64) 8 ∗ X86.ptsToUninit (rb.readReg64 .rsp - 88#64 + 24#64) 8 ∗
       X86.ptsToUninit (rb.readReg64 .rsp - 88#64 + 32#64) 8) := by
    rw [show (40 : Nat) = 8 + (8 + (8 + (8 + 8))) from rfl, X86.ptsToUninit_add (by omega),
      X86.ptsToUninit_add (by omega), BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
      X86.ptsToUninit_add (by omega), BitVec.add_assoc, show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl,
      X86.ptsToUninit_add (by omega), BitVec.add_assoc, show (24#64 : BitVec 64) + 8#64 = 32#64 from rfl]
  rw [hLoc40]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rb0e ∗ X86.ptsToUninit (rb.readReg64 .rsp - 88#64 + 24#64) 8 ∗ _)
    (k_store_u64_uninit (atom := gAtom) (off := 0x0e) (bs := [0x4c#8, 0x89#8, 0x4c#8, 0x24#8, 0x18#8])
      (baseR := .rsp) (src := .r9) (disp := 24#64) (vb := rb.readReg64 .rsp - 88#64) (vs := BitVec.ofNat 64 nDel) (rb := rb0e)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      hsp0e (by rw [hreg0e _ (by decide), hr9]) ?_)
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rb0e ∗ X86.ptsToUninit (rb.readReg64 .rsp - 88#64 + 32#64) 8 ∗ _)
    (k_store_u64_uninit (atom := gAtom) (off := 0x13) (bs := [0x48#8, 0x89#8, 0x4c#8, 0x24#8, 0x20#8])
      (baseR := .rsp) (src := .rcx) (disp := 32#64) (vb := rb.readReg64 .rsp - 88#64) (vs := BitVec.ofNat 64 bs.length) (rb := rb0e)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      hsp0e (by rw [hreg0e _ (by decide), hrcx]) ?_)
  refine k_add_rr (atom := gAtom) (off := 0x18) (bs := [0x48#8, 0x01#8, 0xd6#8]) (dst := .rsi) (src := .rdx)
    (vd := BitVec.ofNat 64 oldCapArg) (vs := BitVec.ofNat 64 deltaCap) hext hreal (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by rw [hreg0e _ (by decide), hrsi]) (by rw [hreg0e _ (by decide), hrdx]) ?_
  rw [← BitVec.ofNat_add]
  refine k_cmp_ri64 (atom := gAtom) (off := 0x1b) (bs := [0x48#8, 0x83#8, 0xfe#8, 0xf7#8]) (r := .rsi)
    (imm := 0xfffffffffffffff7#64) (vr := BitVec.ofNat 64 (oldCapArg + deltaCap)) hext hreal (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by rw [readReg64_mk_flags, readReg64_writeReg64_eq]) ?_
  g_jf 0x1f, [0x0f#8, 0x83#8, 0x1d#8, 0x01#8, 0x00#8, 0x00#8], .ae, 0x11d#64,
    (evalCond_ae_sub64_neg9 (oldCapArg + deltaCap) (by omega) _)
  let rb25 : X86Regs :=
    { rb0e.writeReg64 .rsi (BitVec.ofNat 64 (oldCapArg + deltaCap)) with
      rflags := (computeSub .Q64 (BitVec.ofNat 64 (oldCapArg + deltaCap)) 0xfffffffffffffff7#64 false
        (computeAdd .Q64 (BitVec.ofNat 64 oldCapArg) (BitVec.ofNat 64 deltaCap) false rb0e.rflags.df).2.df).2 }
  g_mov 0x25, [0x4d#8, 0x89#8, 0xc4#8], .r12, .r8, (BitVec.ofNat 64 nCopy),
    (by dsimp only [rb25]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hreg0e _ (by decide), hr8])
  g_mov 0x28, [0x48#8, 0x89#8, 0xfb#8], .rbx, .rdi, strPtr,
    (by rw [readReg64_writeReg64_ne _ (by decide)]; dsimp only [rb25]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hreg0e _ (by decide), hrdi])
  let rb2b := (rb25.writeReg64 .r12 (BitVec.ofNat 64 nCopy)).writeReg64 .rbx strPtr
  have hsp60 : rb.readReg64 .rsp - 88#64 + 0x60#64 = rb.readReg64 .rsp + 8#64 := by bv_omega
  refine X86.Reaches.mono_pre (by rw [hsp60]; sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rb2b ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 0x60#64) .full (BitVec.ofNat 64 newBytes.length) ∗ _)
    (k_mov_rm64 (atom := gAtom) (off := 0x2b) (bs := [0x4c#8, 0x8b#8, 0x74#8, 0x24#8, 0x60#8]) (dst := .r14) (baseR := .rsp)
      (disp := 0x60#64) (vb := rb.readReg64 .rsp - 88#64) (v := BitVec.ofNat 64 newBytes.length) (rb := rb2b) (q := .full)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by dsimp only [rb2b, rb25]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
            readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hsp0e]) ?_)
  rw [hsp60]
  let rb30 := rb2b.writeReg64 .r14 (BitVec.ofNat 64 newBytes.length)
  have hsp30 : rb30.readReg64 .rsp = rb.readReg64 .rsp - 88#64 := by
    dsimp only [rb30, rb2b, rb25]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
      readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hsp0e]
  have hdf30 : rb30.rflags.df = false := by
    dsimp only [rb30, rb2b, rb25]; simp [rflags_writeReg64, computeSub_df, computeAdd_df, hdf0e, hdf]
  have hrdi30 : rb30.readReg64 .rdi = strPtr := by
    dsimp only [rb30, rb2b, rb25]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
      readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hreg0e _ (by decide), hrdi]
  have hrbx30 : rb30.readReg64 .rbx = strPtr := by
    dsimp only [rb30, rb2b]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
  have hrsi30 : rb30.readReg64 .rsi = BitVec.ofNat 64 (oldCapArg + deltaCap) := by
    dsimp only [rb30, rb2b, rb25]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
      readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_eq]
  have hr12_30 : rb30.readReg64 .r12 = BitVec.ofNat 64 nCopy := by
    dsimp only [rb30, rb2b]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
  have hr14_30 : rb30.readReg64 .r14 = BitVec.ofNat 64 newBytes.length := readReg64_writeReg64_eq _ _ _
  -- Case split on SSO vs Long string
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm)
    (X86.sepConj_mono_left _ (libcxxStringAt_cases
      (X86.sepOr_intro_left _ _)
      (fun lcap dptr => X86.Entails.trans
        (X86.sepExists_intro (fun d => LibcxxStringLongAt block strPtr bs lcap d) dptr)
        (X86.Entails.trans
          (X86.sepExists_intro (fun c => ∃ₛ d, LibcxxStringLongAt block strPtr bs c d) lcap)
          (X86.sepOr_intro_right _ _)))))) ?_
  rw [X86.sepOr_sepConj_left]; refine X86.Reaches.or_left ?_ ?_
  · refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ LibcxxStringSsoAt strPtr bs ∗ _)
      (sso_materialize_24 fun slack w0 w1 w2 hle22 hslack hw0b0 hTrip hParts => ?_)
    have hSso24 : (X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full w2) =
        (X86.ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗ X86.ptsTo (strPtr + 1#64) .full bs ∗
         X86.ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
         X86.ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) := by
      rw [← hTrip, hParts]
    refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rb30 ∗
          X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full w2 ∗
          X86.emp ∗ heapPre ∗ X86.ptsTo pNew qNew newBytes ∗
          X86.ptsToUninit (rb.readReg64 .rsp - 88#64) 8 ∗ X86.ptsToUninit (rb.readReg64 .rsp - 88#64 + 8#64) 8 ∗
          X86.ptsToUninit (rb.readReg64 .rsp - 88#64 + 16#64) 8 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 24#64) .full (BitVec.ofNat 64 nDel) ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 32#64) .full (BitVec.ofNat 64 bs.length) ∗
          X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
          X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
          Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 88#64) (cap - 88) ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ ctx) ∗ _) (X86.sepConj_elim_left _ _))
      (g_entry_30 (isLong := false) (oldCap := 0) (oldData := 0#64) (curCap := 22)
        hext hreal hdefNew hdefMem hdefCpy hdefDel hSsoGrow hreq hnd (by omega) hnewLen (by omega) (by omega) rfl hdf hcap
        hAl hGe8 h264 hnew hmemmove hmemcpy hdel ⟨hw0b0, hle22⟩ ⟨rfl, slack, hslack, hSso24⟩
        hsp30 hdf30 hrdi30 hrbx30 hrsi30 hr12_30 hr14_30)
  · rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun lcap => ?_
    rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun dptr => ?_
    unfold LibcxxStringLongAt
    refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ ⌜lcap % 2 = 0 ∧ 24 ≤ lcap ∧ bs.length < lcap ∧ dptr ≠ 0#64 ∧
          dptr.toNat + lcap ≤ X86.X86_USER_VA_LIMIT.toNat⌝ ∗ _)
      (X86.reaches_pure_elim fun ⟨heven, hge24, hlt, hdne, hva⟩ => ?_)
    have hlim : X86.X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl
    refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.codeAt (pl.atomAddr gAtom.id) slice ∗ X86.regsOwn rb30 ∗
          X86.ptsToU64 strPtr .full (BitVec.ofNat 64 lcap ||| 1#64) ∗
          X86.ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          X86.ptsToU64 (strPtr + 16#64) .full dptr ∗
          (X86.ptsTo dptr .full (bs ++ [0#8]) ∗ X86.ptsToUninit (dptr + BitVec.ofNat 64 (bs.length + 1)) (lcap - (bs.length + 1)) ∗ block dptr lcap) ∗
          heapPre ∗ X86.ptsTo pNew qNew newBytes ∗
          X86.ptsToUninit (rb.readReg64 .rsp - 88#64) 8 ∗ X86.ptsToUninit (rb.readReg64 .rsp - 88#64 + 8#64) 8 ∗
          X86.ptsToUninit (rb.readReg64 .rsp - 88#64 + 16#64) 8 ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 24#64) .full (BitVec.ofNat 64 nDel) ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 88#64 + 32#64) .full (BitVec.ofNat 64 bs.length) ∗
          X86.ptsToU64 (rb.readReg64 .rsp + 8#64) .full (BitVec.ofNat 64 newBytes.length) ∗
          X86.ptsToU64 (rb.readReg64 .rsp + 16#64) .full pNew ∗
          Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 88#64) (cap - 88) ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ ctx) ∗ _) (X86.sepConj_elim_left _ _))
      (g_entry_30 (isLong := true) (oldCap := lcap) (oldData := dptr) (curCap := lcap - 1)
        hext hreal hdefNew hdefMem hdefCpy hdefDel hSsoGrow hreq hnd (by omega) hnewLen (by omega) (by omega) rfl hdf hcap
        hAl hGe8 h264 hnew hmemmove hmemcpy hdel ⟨hge24, heven, rfl, rfl, hdne⟩ ⟨rfl, hlt, hva⟩
        hsp30 hdf30 hrdi30 hrbx30 hrsi30 hr12_30 hr14_30)

end VerifiedLibraries.LibcxxX86
