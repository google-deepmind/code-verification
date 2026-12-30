/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Spec.Top
public import CaseStudies.MiniThreadRT.Proofs.Programs.PipelineReverseHelpers

import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
import CaseStudies.MiniThreadRT.Proofs.Programs.RegProj
import ProofLib.Arm64.Concurrent.Lib.SeqLift
import ProofLib.Arm64.BV.Decode
import ProofLib.Core.BV.FlagsCore
import ProofLib.Arm64.Process.FastElf
import ProofLib.Core.Process.FastElfCore

/-!
# Pipeline-Reverse Worker Stage 1 Proof (`stage1_fn`)

Proves the concurrent Iris-ARM64 specification for `stage1_fn` parametrically over an abstract
`rt : MiniThreadRTIface Extra pipeAddrs` (without unfolding any runtime predicates):
splits `g_work[0..len)` into 256-byte chunks, copies `g_data[i..end)` into each chunk, reverses it
in-place with `reverse_bytes`, transfers exclusive ownership into `g_ch1` (`rev = true`), and
closes `g_ch1`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace CaseStudies.MiniThreadRT.Proofs.Programs.PipelineReverse

open Arm64 Arm64.Process AtomSep.MtIris AtomSep.ObjLink
open AtomSep (MachineRegs fragCodeAt)
open Iris Iris.BI
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT
open CaseStudies.MiniThreadRT.Proofs.Runtime
open CaseStudies.MiniThreadRT.Proofs.Programs.RegProj

/-! ## 1. Linked `stage1_fn` Code Words & Opaque Contexts -/

/-- Exact 55 linked machine words of `stage1_fn` (`0x101050c..0x10105e8`, file offset `0x50c`). -/
private def stage1Words : List (BitVec 32) :=
  [ 0xf81a0ffe#32, 0xa90457f6#32, 0xf9400815#32, 0xa9016ffc#32, 0xa90267fa#32, 0xa9035ff8#32, 0xa9054ff4#32, 0xb40004f5#32, -- +0x00
    0xa9405c18#32, 0xaa1f03f6#32, 0xaa1f03fb#32, 0x52802019#32, 0xd503201f#32, 0x10081493#32, 0xaa1703fa#32, 0xeb1902bf#32, -- +0x20
    0x9104037c#32, 0x9a9932a8#32, 0x8b160108#32, 0xf100051f#32, 0x9a9f8508#32, 0xeb15039f#32, 0x9a953389#32, 0xeb1b0134#32, -- +0x40
    0x540000e0#32, 0xaa1803e9#32, 0xaa1a03ea#32, 0x3840152b#32, 0xf1000508#32, 0x3800154b#32, 0x54ffffa1#32, 0x8b1b02e0#32, -- +0x60
    0xaa1403e1#32, 0x97ffffd1#32, 0x8b1b02e1#32, 0xaa1303e0#32, 0xaa1403e2#32, 0xaa1f03e3#32, 0x97ffff3d#32, 0x91040339#32, -- +0x80
    0xd10402d6#32, 0xeb15039f#32, 0x9104035a#32, 0x91040318#32, 0xaa1c03fb#32, 0x54fffc43#32, 0xa9454ff4#32, 0xd503201f#32, -- +0xa0
    0x10081020#32, 0xa94457f6#32, 0xa9435ff8#32, 0xa94267fa#32, 0xa9416ffc#32, 0xf84607fe#32, 0x17ffff98#32 ] -- +0xc0

private theorem stage1Words_len : stage1Words.length = 55 := rfl

private theorem stage1_slice_check :
    FastElfCore.checkSortedSubslices pipelineReverseBytes
      [(0x50c, wordsToBytes stage1Words)] = true := by
  exact_refl_true

private theorem stage1_slice_eq_words :
    (pipelineReverseBytes.drop 0x50c).take 220 = wordsToBytes stage1Words := by
  have h := (FastElfCore.checkSortedSubslices_mem_sound stage1_slice_check
    (off := 0x50c) (slice := wordsToBytes stage1Words) (by simp)).2
  have hlen : (wordsToBytes stage1Words).length = 220 := by
    rw [wordsToBytes_length, stage1Words_len]
  rw [hlen] at h
  exact h

private theorem stage1_frag_to_codeWords {Extra : Nat → Iris.GFunctor} :
    ownMtFrag (Extra := Extra)
      (atTid mainTid (fragCodeAt addrStage1 ((pipelineReverseBytes.drop 0x50c).take 220))) ⊢
      codeWords (Extra := Extra) addrStage1 stage1Words := by
  rw [stage1_slice_eq_words]
  exact codeWords_of_frag addrStage1 stage1Words (by rw [stage1Words_len]; omega)

private theorem stage1Base_add_mul4_mod4 (i : Nat) :
    (addrStage1 + BitVec.ofNat 64 (4 * i)).toNat % 4 = 0 := by
  have h := BitVec.toNat_add addrStage1 (BitVec.ofNat 64 (4 * i))
  have hb : addrStage1.toNat = 0x101050c := rfl
  have hi : (BitVec.ofNat 64 (4 * i)).toNat = (4 * i) % 2 ^ 64 := by simp only [BitVec.toNat_ofNat]
  rw [h, hb, hi]
  omega

private theorem add_off_eq (base a b c : BitVec 64) (h : a + b = c) :
    base + a + b = base + c := by
  rw [BitVec.add_assoc, h]

private theorem bv_ofNat_add_256 (k : Nat) :
    BitVec.ofNat 64 (k * 256) + BitVec.ofNat 64 256 = BitVec.ofNat 64 ((k + 1) * 256) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.succ_mul]

private theorem bv_add_chunk256 (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (k * 256) + BitVec.ofNat 64 256 = base + BitVec.ofNat 64 ((k + 1) * 256) := by
  rw [BitVec.add_assoc, bv_ofNat_add_256]

private theorem bv_sub_zero_chunk256 (k : Nat) :
    (0#64 - BitVec.ofNat 64 (k * 256)) - (0x100#12 : BitVec 12).zeroExtend 64 =
      0#64 - BitVec.ofNat 64 ((k + 1) * 256) := by
  change (0#64 - BitVec.ofNat 64 (k * 256)) - BitVec.ofNat 64 256 = _
  rw [BitVec.sub_sub, bv_ofNat_add_256]

private theorem bv_add_imm256_next (k : Nat) :
    BitVec.ofNat 64 (k * 256 + 256) + (0x100#12 : BitVec 12).zeroExtend 64 =
      BitVec.ofNat 64 ((k + 1) * 256 + 256) := by
  change BitVec.ofNat 64 (k * 256 + 256) + BitVec.ofNat 64 256 = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.succ_mul]

private theorem bv_chunk256_succ (k : Nat) :
    BitVec.ofNat 64 (k * 256 + 256) = BitVec.ofNat 64 ((k + 1) * 256) := by
  rw [Nat.succ_mul]

private theorem nat_eq_numChunks_of_not_lt {len k : Nat} (hk : k < numChunks len)
    (hmore : ¬ (k + 1) * 256 < len) : k + 1 = numChunks len := by
  have : ¬ (k + 1 < numChunks len) := mt (lt_numChunks_iff len (k + 1)).mp hmore
  omega

private theorem stage1_sp_mod16 : (addrStack1Top - 96#64).toNat % 16 = 0 := by decide
private theorem stage1_top_mod16 : addrStack1Top.toNat % 16 = 0 := by decide

/-! ## 2. O(1) `codeWords`-Indexed Steppers & RegProj Evaluators -/

section Stage1Steps

variable {Extra : Nat → Iris.GFunctor}

/-- Persistent context carried through all `stage1_fn` stages. -/
private noncomputable def Stage1Ctx [InConstG Extra (GhostVarUR Nat)]
    (rt : MiniThreadRTIface Extra pipeAddrs)
    (data : List (BitVec 8)) (γs1 γr1 : Iris.GName) : MtIPropFor Extra :=
  iprop(codeWords (Extra := Extra) addrStage1 stage1Words ∗
        rt.RuntimeCode ∗
        codeWords (Extra := Extra) addrRevBytes reverseBytesWords ∗
        rt.Chan nCh1Mu nCh1Seq addrCh1 addrCh1Buf 4 (pipeUserGhost (Extra := Extra) addrWork data true γs1 γr1) ∗
        erasedTrace)

private instance instPersistentStage1Ctx [InConstG Extra (GhostVarUR Nat)]
    (rt : MiniThreadRTIface Extra pipeAddrs)
    (data : List (BitVec 8)) (γs1 γr1 : Iris.GName) :
    Persistent (Stage1Ctx rt data γs1 γr1) := by
  unfold Stage1Ctx; infer_instance

private theorem intro_pure_hyp {P : Prop} {Q : MtIPropFor Extra} (hP : P) :
    iprop(⌜P⌝ -∗ Q) ⊢ Q :=
  BI.sep_emp.mpr.trans ((BI.sep_mono .rfl (BI.pure_intro hP)).trans (BI.wand_elim .rfl))

private theorem evalPureWord?_of_dec {pc : BitVec 64} {w : BitVec 32} {inst : Instr}
    {rb : MachineRegs} {res : Option (BitVec 64 × MachineRegs)}
    (hdec : Arm64.decode w = some inst)
    (hpure : ProofLib.Arm64.Concurrent.Lib.isPureRegInstr inst = true)
    (heval : AtomSep.evalPureInstr? pc inst rb = res) :
    evalPureWord? pc w rb = res := by
  unfold evalPureWord?
  rw [hdec]
  simp only [hpure, ↓reduceIte, heval]

/-- Opaque bundle of `stage1_fn`'s 12 callee-saved stack slots `[addrStack1Top - 96 .. addrStack1Top)`. -/
private noncomputable def Stage1SavedFrame
    (s30 pad s28 s27 s26 s25 s24 s23 s22 s21 s20 s19 : BitVec 64) : MtIPropFor Extra :=
  iprop(ptsTo64 (addrStack1Top - 96#64) (.own 1) s30 ∗
        ptsTo64 (addrStack1Top - 96#64 + 8#64) (.own 1) pad ∗
        ptsTo64 (addrStack1Top - 96#64 + 16#64) (.own 1) s28 ∗
        ptsTo64 (addrStack1Top - 96#64 + 24#64) (.own 1) s27 ∗
        ptsTo64 (addrStack1Top - 96#64 + 32#64) (.own 1) s26 ∗
        ptsTo64 (addrStack1Top - 96#64 + 40#64) (.own 1) s25 ∗
        ptsTo64 (addrStack1Top - 96#64 + 48#64) (.own 1) s24 ∗
        ptsTo64 (addrStack1Top - 96#64 + 56#64) (.own 1) s23 ∗
        ptsTo64 (addrStack1Top - 96#64 + 64#64) (.own 1) s22 ∗
        ptsTo64 (addrStack1Top - 96#64 + 72#64) (.own 1) s21 ∗
        ptsTo64 (addrStack1Top - 96#64 + 80#64) (.own 1) s20 ∗
        ptsTo64 (addrStack1Top - 96#64 + 88#64) (.own 1) s19)

private theorem wpStop_s1_pure {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {i : Nat} {w : BitVec 32} {pc pc' : BitVec 64} {rb rb' : MachineRegs}
    (hget : stage1Words[i]? = some w)
    (hpc : pc = addrStage1 + BitVec.ofNat 64 (4 * i))
    (heval : evalPureWord? pc w rb = some (pc', rb')) :
    iprop(codeWords (Extra := Extra) addrStage1 stage1Words ∗ erasedTrace ∗
          regsOwnAt tid rb ∗
          (regsOwnAt tid rb' -∗ wpStop Program.pureMem stop tid ⊤ pc')) ⊢
      wpStop Program.pureMem stop tid ⊤ pc := by
  have hcw := codeWords_lookup (Extra := Extra) (pc := addrStage1) (addr := pc) i hget hpc
  have hal : pc.toNat % 4 = 0 := by rw [hpc]; exact stage1Base_add_mul4_mod4 i
  mt_start as ⟨#hC, ⟨#hEr, ⟨hR, hCont⟩⟩⟩
  mt_apply (entails_cut_pipe hcw); mt_splitl []; · mt_exact hC
  mt_intro #hW
  mt_step using heval
  mt_apply hCont; mt_exact hR

private theorem wpStop_s1_nop_adr {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {i : Nat} {w1 : BitVec 32} {pc pc1 pc' target imm : BitVec 64} {rd : Reg} {rb : MachineRegs}
    (hget0 : stage1Words[i]? = some 0xd503201f#32)
    (hget1 : stage1Words[i + 1]? = some w1)
    (hpc : pc = addrStage1 + BitVec.ofNat 64 (4 * i))
    (hpc1 : pc1 = addrStage1 + BitVec.ofNat 64 (4 * (i + 1)))
    (hstep0 : pc + 4#64 = pc1)
    (hdec1 : Arm64.decode w1 = some (.adr false rd imm))
    (himm : imm = target - pc1)
    (hpc' : pc1 + 4#64 = pc') :
    iprop(codeWords (Extra := Extra) addrStage1 stage1Words ∗ erasedTrace ∗
          regsOwnAt tid rb ∗
          (regsOwnAt tid (rb.writeReg64 rd target) -∗ wpStop Program.pureMem stop tid ⊤ pc')) ⊢
      wpStop Program.pureMem stop tid ⊤ pc := by
  have hdecNop : Arm64.decode 0xd503201f#32 = some .nop := by decide
  have hev0 : evalPureWord? pc 0xd503201f#32 rb = some (pc1, rb) :=
    evalPureWord?_of_dec hdecNop rfl (by rw [AtomSep.evalPureInstr?_nop, hstep0])
  rw [himm] at hdec1
  have hev1 : evalPureWord? pc1 w1 rb = some (pc', rb.writeReg64 rd target) :=
    evalPureWord?_of_dec hdec1 rfl (by rw [AtomSep.evalPureInstr?_adr, hpc'])
  mt_start as ⟨#hC, ⟨#hEr, ⟨hR, hCont⟩⟩⟩
  mt_apply (wpStop_s1_pure hget0 hpc hev0)
  mt_splitl []; · mt_exact hC
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  mt_apply (wpStop_s1_pure hget1 hpc1 hev1)
  mt_splitl []; · mt_exact hC
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_exact hCont

private theorem wpStop_s1_bl {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {i : Nat} {w : BitVec 32} {pc dest retAddr imm : BitVec 64} {rb : MachineRegs}
    (hget : stage1Words[i]? = some w)
    (hpc : pc = addrStage1 + BitVec.ofNat 64 (4 * i))
    (hdec : Arm64.decode w = some (.bl imm))
    (hdest : imm = dest - pc)
    (hret : pc + 4#64 = retAddr) :
    iprop(codeWords (Extra := Extra) addrStage1 stage1Words ∗ erasedTrace ∗
          regsOwnAt tid rb ∗
          (regsOwnAt tid (rb.writeReg64 .x30 retAddr) -∗ wpStop Program.pureMem stop tid ⊤ dest)) ⊢
      wpStop Program.pureMem stop tid ⊤ pc := by
  rw [hdest] at hdec
  have hev : evalPureWord? pc w rb = some (dest, rb.writeReg64 .x30 retAddr) :=
    evalPureWord?_of_dec hdec rfl (by rw [AtomSep.evalPureInstr?_branch_bl, hret]; rfl)
  exact wpStop_s1_pure hget hpc hev

private theorem wpStop_s1_b {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {i : Nat} {w : BitVec 32} {pc dest imm : BitVec 64} {rb : MachineRegs}
    (hget : stage1Words[i]? = some w)
    (hpc : pc = addrStage1 + BitVec.ofNat 64 (4 * i))
    (hdec : Arm64.decode w = some (.b imm))
    (hdest : imm = dest - pc) :
    iprop(codeWords (Extra := Extra) addrStage1 stage1Words ∗ erasedTrace ∗
          regsOwnAt tid rb ∗
          (regsOwnAt tid rb -∗ wpStop Program.pureMem stop tid ⊤ dest)) ⊢
      wpStop Program.pureMem stop tid ⊤ pc := by
  rw [hdest] at hdec
  have hev : evalPureWord? pc w rb = some (dest, rb) :=
    evalPureWord?_of_dec hdec rfl (by rw [AtomSep.evalPureInstr?_branch_b])
  exact wpStop_s1_pure hget hpc hev

private theorem wpStop_s1_ldp64_off {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {i : Nat} {w : BitVec 32} {pc pc' ea ea2 off v1 v2 : BitVec 64}
    {rn rt1 rt2 : Reg} {rb : MachineRegs}
    (hget : stage1Words[i]? = some w)
    (hpc : pc = addrStage1 + BitVec.ofNat 64 (4 * i))
    (hpc' : pc + 4#64 = pc')
    (hdec : Arm64.decode w = some (.ldp .W64 false rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0)
    (hea : rb.readReg64 rn + off = ea) (hea2 : ea + 8#64 = ea2) :
    iprop(codeWords (Extra := Extra) addrStage1 stage1Words ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ ptsTo64 ea (.own 1) v1 ∗ ptsTo64 ea2 (.own 1) v2 ∗
          ((regsOwnAt tid ((rb.writeReg64 rt1 v1).writeReg64 rt2 v2) ∗
            ptsTo64 ea (.own 1) v1 ∗ ptsTo64 ea2 (.own 1) v2) -∗
            wpStop Program.pureMem stop tid ⊤ pc')) ⊢
      wpStop Program.pureMem stop tid ⊤ pc := by
  have hcw := codeWords_lookup (Extra := Extra) (pc := addrStage1) (addr := pc) i hget hpc
  have hal : pc.toNat % 4 = 0 := by rw [hpc]; exact stage1Base_add_mul4_mod4 i
  have hstep := wpOneStep_ldp64_offset (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := tid) (E := ⊤)
    (pc := pc) (ea := ea) (off := off) (word := w) (v1 := v1) (v2 := v2)
    (rn := rn) (rt1 := rt1) (rt2 := rt2) (dq := .own 1) (rb := rb) hal hdec hsp hea
  rw [hea2, hpc'] at hstep
  mt_start as ⟨#hC, ⟨#hEr, ⟨hR, ⟨hM1, ⟨hM2, hCont⟩⟩⟩⟩⟩
  mt_apply (entails_cut_pipe hcw); mt_splitl []; · mt_exact hC
  mt_intro #hW
  mt_apply (wpStop_one_step_pipe hstep)
  mt_splitl [hR, hM1, hM2]
  · mt_splitl []; · mt_exact hW
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hM1]; · mt_exact hM1
    mt_exact hM2
  mt_exact hCont

private theorem wpStop_s1_stp64_sp {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {i : Nat} {w : BitVec 32} {pc pc' ea ea2 off old1 old2 val1 val2 : BitVec 64}
    {rt1 rt2 : Reg} {rb : MachineRegs} {r : ExclRes}
    (hget : stage1Words[i]? = some w)
    (hpc : pc = addrStage1 + BitVec.ofNat 64 (4 * i))
    (hpc' : pc + 4#64 = pc')
    (hdec : Arm64.decode w = some (.stp .W64 rt1 rt2 (.Offset .sp off)))
    (hsp16 : rb.sp.toNat % 16 = 0)
    (hea : rb.sp + off = ea) (hea2 : ea + 8#64 = ea2)
    (hv1 : rb.readReg64 rt1 = val1) (hv2 : rb.readReg64 rt2 = val2) :
    iprop(codeWords (Extra := Extra) addrStage1 stage1Words ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsTo64 ea (.own 1) old1 ∗ ptsTo64 ea2 (.own 1) old2 ∗
          ((regsOwnAt tid rb ∗ exclMonAt tid none ∗
            ptsTo64 ea (.own 1) val1 ∗ ptsTo64 ea2 (.own 1) val2) -∗
            wpStop Program.pureMem stop tid ⊤ pc')) ⊢
      wpStop Program.pureMem stop tid ⊤ pc := by
  have hcw := codeWords_lookup (Extra := Extra) (pc := addrStage1) (addr := pc) i hget hpc
  have hal : pc.toNat % 4 = 0 := by rw [hpc]; exact stage1Base_add_mul4_mod4 i
  have hstep := wpOneStep_stp64_offset (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := tid) (E := ⊤)
    (pc := pc) (ea := ea) (off := off) (word := w) (old1 := old1) (old2 := old2)
    (rn := .sp) (rt1 := rt1) (rt2 := rt2) (rb := rb) (r := r) hal hdec (fun _ => hsp16)
    (by change rb.sp + off = ea; exact hea)
  rw [hea2, hv1, hv2, hpc'] at hstep
  mt_start as ⟨#hC, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hM1, ⟨hM2, hCont⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut_pipe hcw); mt_splitl []; · mt_exact hC
  mt_intro #hW
  mt_apply (wpStop_one_step_pipe hstep)
  mt_splitl [hR, hEx, hM1, hM2]
  · mt_splitl []; · mt_exact hW
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hM1]; · mt_exact hM1
    mt_exact hM2
  mt_exact hCont

private theorem wpStop_s1_ldr64_off {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {i : Nat} {w : BitVec 32} {pc pc' ea off v : BitVec 64}
    {rn rt : Reg} {rb : MachineRegs}
    (hget : stage1Words[i]? = some w)
    (hpc : pc = addrStage1 + BitVec.ofNat 64 (4 * i))
    (hpc' : pc + 4#64 = pc')
    (hdec : Arm64.decode w = some (.ldr .W64 .W64 false rt (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0)
    (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWords (Extra := Extra) addrStage1 stage1Words ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ ptsTo64 ea (.own 1) v ∗
          ((regsOwnAt tid (rb.writeReg64 rt v) ∗ ptsTo64 ea (.own 1) v) -∗
            wpStop Program.pureMem stop tid ⊤ pc')) ⊢
      wpStop Program.pureMem stop tid ⊤ pc := by
  have hcw := codeWords_lookup (Extra := Extra) (pc := addrStage1) (addr := pc) i hget hpc
  have hal : pc.toNat % 4 = 0 := by rw [hpc]; exact stage1Base_add_mul4_mod4 i
  have hstep := wpOneStep_ldr64_off (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := tid) (E := ⊤)
    (pc := pc) (ea := ea) (off := off) (word := w) (v := v)
    (rn := rn) (rt := rt) (dq := .own 1) (rb := rb) hal hdec hsp hea
  rw [hpc'] at hstep
  mt_start as ⟨#hC, ⟨#hEr, ⟨hR, ⟨hM, hCont⟩⟩⟩⟩
  mt_apply (entails_cut_pipe hcw); mt_splitl []; · mt_exact hC
  mt_intro #hW
  mt_apply (wpStop_one_step_pipe hstep)
  mt_splitl [hR, hM]
  · mt_splitl []; · mt_exact hW
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_exact hM
  mt_exact hCont

private theorem wpStop_s1_ldr64_postIdx {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {i : Nat} {w : BitVec 32} {pc pc' ea off v : BitVec 64}
    {rt : Reg} {rb : MachineRegs}
    (hget : stage1Words[i]? = some w)
    (hpc : pc = addrStage1 + BitVec.ofNat 64 (4 * i))
    (hpc' : pc + 4#64 = pc')
    (hdec : Arm64.decode w = some (.ldr .W64 .W64 false rt (.PostIndex .sp off)))
    (hsp16 : rb.sp.toNat % 16 = 0)
    (hea : rb.sp = ea) :
    iprop(codeWords (Extra := Extra) addrStage1 stage1Words ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ ptsTo64 ea (.own 1) v ∗
          ((regsOwnAt tid ((rb.writeReg64 .sp (ea + off)).writeReg64 rt v) ∗ ptsTo64 ea (.own 1) v) -∗
            wpStop Program.pureMem stop tid ⊤ pc')) ⊢
      wpStop Program.pureMem stop tid ⊤ pc := by
  have hcw := codeWords_lookup (Extra := Extra) (pc := addrStage1) (addr := pc) i hget hpc
  have hal : pc.toNat % 4 = 0 := by rw [hpc]; exact stage1Base_add_mul4_mod4 i
  have hstep := wpOneStep_ldr64_postIdx (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := tid) (E := ⊤)
    (pc := pc) (ea := ea) (off := off) (word := w) (v := v)
    (rn := .sp) (rt := rt) (dq := .own 1) (rb := rb) hal hdec (fun _ => hsp16)
    (by change rb.sp = ea; exact hea)
  rw [hpc'] at hstep
  mt_start as ⟨#hC, ⟨#hEr, ⟨hR, ⟨hM, hCont⟩⟩⟩⟩
  mt_apply (entails_cut_pipe hcw); mt_splitl []; · mt_exact hC
  mt_intro #hW
  mt_apply (wpStop_one_step_pipe hstep)
  mt_splitl [hR, hM]
  · mt_splitl []; · mt_exact hW
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_exact hM
  mt_exact hCont

private theorem wpStop_s1_str64_preIdx {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {i : Nat} {w : BitVec 32} {pc pc' ea off old val : BitVec 64}
    {rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (hget : stage1Words[i]? = some w)
    (hpc : pc = addrStage1 + BitVec.ofNat 64 (4 * i))
    (hpc' : pc + 4#64 = pc')
    (hdec : Arm64.decode w = some (.str .W64 rt (.PreIndex .sp off)))
    (hsp16 : rb.sp.toNat % 16 = 0)
    (hea : rb.sp + off = ea) (hval : rb.readReg64 rt = val) :
    iprop(codeWords (Extra := Extra) addrStage1 stage1Words ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo64 ea (.own 1) old ∗
          ((regsOwnAt tid (rb.writeReg64 .sp ea) ∗ exclMonAt tid none ∗ ptsTo64 ea (.own 1) val) -∗
            wpStop Program.pureMem stop tid ⊤ pc')) ⊢
      wpStop Program.pureMem stop tid ⊤ pc := by
  have hcw := codeWords_lookup (Extra := Extra) (pc := addrStage1) (addr := pc) i hget hpc
  have hal : pc.toNat % 4 = 0 := by rw [hpc]; exact stage1Base_add_mul4_mod4 i
  have hstep := wpOneStep_str64_preIdx (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := tid) (E := ⊤)
    (pc := pc) (ea := ea) (off := off) (word := w) (old := old)
    (rn := .sp) (rt := rt) (rb := rb) (r := r) hal hdec (fun _ => hsp16)
    (by change rb.sp + off = ea; exact hea)
  rw [hval, hpc'] at hstep
  mt_start as ⟨#hC, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hM, hCont⟩⟩⟩⟩⟩
  mt_apply (entails_cut_pipe hcw); mt_splitl []; · mt_exact hC
  mt_intro #hW
  mt_apply (wpStop_one_step_pipe hstep)
  mt_splitl [hR, hEx, hM]
  · mt_splitl []; · mt_exact hW
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hEx]; · mt_exact hEx
    mt_exact hM
  mt_exact hCont

-- Clean RegProj-based `evalPureWord?` evaluators
private theorem s1_eval_addImm64 {pc pc' : BitVec 64} {w : BitVec 32}
    {rd : Reg} (rn : Reg) (imm : BitVec 12) {rb : MachineRegs} {a v : BitVec 64}
    (hdec : Arm64.decode w = some (.addSubImm .W64 .ADD rd rn imm false))
    (hpc : pc + 4#64 = pc') (hrn : rb.readReg64 rn = a) (hv : a + imm.zeroExtend 64 = v) :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd v) := by
  rw [evalPure_add_imm64 pc w rd rn imm rb hdec, hrn, hv, hpc]

private theorem s1_eval_subImm64 {pc pc' : BitVec 64} {w : BitVec 32}
    {rd : Reg} (rn : Reg) (imm : BitVec 12) {rb : MachineRegs} {a v : BitVec 64}
    (hdec : Arm64.decode w = some (.addSubImm .W64 .SUB rd rn imm false))
    (hpc : pc + 4#64 = pc') (hrn : rb.readReg64 rn = a) (hv : a - imm.zeroExtend 64 = v) :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd v) := by
  rw [evalPure_sub_imm64 pc w rd rn imm rb hdec, hrn, hv, hpc]

private theorem s1_eval_addReg64 {pc pc' : BitVec 64} {w : BitVec 32}
    {rd : Reg} (rn rm : Reg) {rb : MachineRegs} {a b v : BitVec 64}
    (hdec : Arm64.decode w = some (.addSubShift .W64 .ADD rd rn rm .LSL 0))
    (hpc : pc + 4#64 = pc') (hrn : rb.readReg64 rn = a) (hrm : rb.readReg64 rm = b)
    (hv : a + b = v) :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd v) := by
  rw [evalPure_add_reg64 pc w rd rn rm rb hdec, hrn, hrm, hv, hpc]

private theorem s1_eval_cmp64 {pc pc' : BitVec 64} {w : BitVec 32}
    (rn rm : Reg) {rb : MachineRegs} {a b : BitVec 64}
    (hdec : Arm64.decode w = some (.addSubShift .W64 .SUBS .xzr rn rm .LSL 0))
    (hpc : pc + 4#64 = pc') (hrn : rb.readReg64 rn = a) (hrm : rb.readReg64 rm = b) :
    evalPureWord? pc w rb = some (pc', rb.setPState (AtomSep.subPState a b)) := by
  rw [evalPure_subs_reg64 pc w .xzr rn rm rb hdec, hrn, hrm, writeReg64_xzr, hpc]; rfl

private theorem s1_eval_subs64 {pc pc' : BitVec 64} {w : BitVec 32}
    {rd : Reg} (rn rm : Reg) {rb : MachineRegs} {a b v : BitVec 64}
    (hdec : Arm64.decode w = some (.addSubShift .W64 .SUBS rd rn rm .LSL 0))
    (hpc : pc + 4#64 = pc') (hrn : rb.readReg64 rn = a) (hrm : rb.readReg64 rm = b)
    (hv : a - b = v) :
    evalPureWord? pc w rb = some (pc', (rb.writeReg64 rd v).setPState (AtomSep.subPState a b)) := by
  rw [evalPure_subs_reg64 pc w rd rn rm rb hdec, hrn, hrm, hv, hpc]; rfl

private theorem s1_eval_cmpImm64 {pc pc' : BitVec 64} {w : BitVec 32}
    (rn : Reg) (imm : BitVec 12) {rb : MachineRegs} {a : BitVec 64}
    (hdec : Arm64.decode w = some (.addSubImm .W64 .SUBS .xzr rn imm false))
    (hpc : pc + 4#64 = pc') (hrn : rb.readReg64 rn = a) :
    evalPureWord? pc w rb = some (pc', rb.setPState (AtomSep.subPState a (imm.zeroExtend 64))) := by
  rw [evalPure_cmp_imm64 pc w rn imm rb hdec, hrn, hpc]; rfl

private theorem s1_eval_csel64_CC {pc pc' : BitVec 64} {w : BitVec 32}
    {rd : Reg} (rn rm : Reg) {rb : MachineRegs} {a b v : BitVec 64}
    (hdec : Arm64.decode w = some (.condSelect .W64 .CSEL rd rn rm .CC))
    (hpc : pc + 4#64 = pc') (hp : rb.pstate = AtomSep.subPState a b)
    (hrn : rb.readReg64 rn = a) (hrm : rb.readReg64 rm = b)
    (hv : (if decide (a < b) then a else b) = v) :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd v) := by
  rw [evalPure_csel64 pc w rd rn rm .CC rb hdec, hp, AtomSep.conditionHolds_CC_subPState,
      hrn, hrm, hv, hpc]

private theorem s1_eval_csinc64_HI {pc pc' : BitVec 64} {w : BitVec 32}
    {rd : Reg} (rn : Reg) {rb : MachineRegs} {a b v : BitVec 64}
    (hdec : Arm64.decode w = some (.condSelect .W64 .CSINC rd rn .xzr .HI))
    (hpc : pc + 4#64 = pc') (hp : rb.pstate = AtomSep.subPState a b)
    (hrn : rb.readReg64 rn = a)
    (hv : (if decide (b < a) then a else 1#64) = v) :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd v) := by
  rw [evalPure_csinc64 pc w rd rn .xzr .HI rb hdec, hp, AtomSep.conditionHolds_HI_subPState,
      hrn, readReg64_xzr, show (0#64 : BitVec 64) + 1#64 = 1#64 from rfl, hv, hpc]

private theorem s1_eval_mov64 {pc pc' : BitVec 64} {w : BitVec 32}
    {rd : Reg} (rm : Reg) {rb : MachineRegs} {v : BitVec 64}
    (hdec : Arm64.decode w = some (.logicalShift .W64 .ORR rd .xzr rm .LSL 0))
    (hpc : pc + 4#64 = pc') (hrm : rb.readReg64 rm = v) :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd v) := by
  rw [evalPure_mov_gpr pc w rd rm rb hdec, hrm, hpc]

private theorem s1_eval_movz32 {pc pc' : BitVec 64} {w : BitVec 32}
    {rd : Reg} (imm : BitVec 16) (sh : Nat) {rb : MachineRegs} {v : BitVec 64}
    (hdec : Arm64.decode w = some (.moveWide .W32 .MOVZ rd imm sh))
    (hpc : pc + 4#64 = pc') (hv : ((imm.zeroExtend 64 <<< sh).truncate 32).zeroExtend 64 = v) :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd v) := by
  rw [evalPure_movz32 pc w rd imm sh rb hdec, hv, hpc]

private theorem s1_eval_bcond {pc pc' : BitVec 64} {w : BitVec 32}
    (cc : CondCode) (off : BitVec 64) {rb : MachineRegs} (taken : Bool)
    (hdec : Arm64.decode w = some (.bCond cc off))
    (ht : Arm64.ConditionHolds cc rb.pstate = taken)
    (hpc : (if taken = true then pc + off else pc + 4#64) = pc') :
    evalPureWord? pc w rb = some (pc', rb) := by
  rw [evalPure_bcond pc w cc off rb hdec, ht, hpc]

private theorem s1_eval_cbz64 {pc pc' : BitVec 64} {w : BitVec 32}
    (rt : Reg) (off : BitVec 64) {rb : MachineRegs} {v : BitVec 64} (taken : Bool)
    (hdec : Arm64.decode w = some (.cbz .W64 false rt off))
    (hrt : rb.readReg64 rt = v) (ht : (v == 0#64) = taken)
    (hpc : (if taken = true then pc + off else pc + 4#64) = pc') :
    evalPureWord? pc w rb = some (pc', rb) := by
  rw [evalPure_cbz64 pc w rt off rb hdec, hrt, ht, hpc]

end Stage1Steps

/-! ## 3. Focused `stage1_fn` Stages (`epilogue`, `loop`, `prologue`, `stage1_fn_spec`) -/

section Stage1

variable {Extra : Nat → Iris.GFunctor} [InConstG Extra (GhostVarUR Nat)]
variable (rt : MiniThreadRTIface Extra pipeAddrs)

/-- Epilogue (`+0xb8..+0xd8`): restore callee-saved registers & tail-call `mt_chan_close(&g_ch1)`. -/
private theorem stage1_epilogue {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {data : List (BitVec 8)} {γs1 γr1 : Iris.GName}
    {rb : MachineRegs} {r : ExclRes}
    {s30 pad s28 s27 s26 s25 s24 s23 s22 s21 s20 s19 : BitVec 64}
    (hsp : rb.sp = addrStack1Top - 96#64) :
    iprop(Stage1Ctx rt data γs1 γr1 ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ghostHalf (Extra := Extra) γs1 (numChunks data.length) ∗
          Stage1SavedFrame s30 pad s28 s27 s26 s25 s24 s23 s22 s21 s20 s19 ∗
          (∀ rb' : MachineRegs, (regsOwnAt tid rb' ∗ erasedTrace) -∗ wpStop Program.pureMem stop tid ⊤ s30)) ⊢
      wpStop Program.pureMem stop tid ⊤ (addrStage1 + 0xb8#64) := by
  have hsp16 : rb.sp.toNat % 16 = 0 := by rw [hsp]; exact stage1_sp_mod16
  unfold Stage1Ctx Stage1SavedFrame
  mt_start as ⟨⟨#hCode, ⟨#hRt, ⟨#hRev, ⟨#hCh1, #hEr⟩⟩⟩⟩, ⟨hR, ⟨hEx, ⟨hGn, ⟨⟨hF0, ⟨hF8, ⟨hF10, ⟨hF18, ⟨hF20, ⟨hF28, ⟨hF30, ⟨hF38, ⟨hF40, ⟨hF48, ⟨hF50, hF58⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, hK⟩⟩⟩⟩⟩
  -- +0xb8: ldp x20, x19, [sp, #0x50]
  mt_apply (wpStop_s1_ldp64_off (i := 46) (pc' := addrStage1 + 0xbc#64)
    (ea := addrStack1Top - 96#64 + 80#64) (ea2 := addrStack1Top - 96#64 + 88#64)
    (off := 80#64) (v1 := s20) (v2 := s19) (rn := .sp) (rt1 := .x20) (rt2 := .x19) (rb := rb)
    rfl rfl rfl (by decide) (fun _ => hsp16) (by reg_proj [hsp]) (add_off_eq _ _ _ _ rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hF50]; · mt_exact hF50
  mt_splitl [hF58]; · mt_exact hF58
  mt_intro ⟨hR, ⟨hF50, hF58⟩⟩
  -- +0xbc..+0xc0: nop; adr x0, g_ch1
  let rb1 : MachineRegs := (rb.writeReg64 .x20 s20).writeReg64 .x19 s19
  mt_apply (wpStop_s1_nop_adr (i := 47) (rd := .x0) (target := addrCh1)
    (pc' := addrStage1 + 0xc4#64) (rb := rb1) rfl rfl rfl rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0xc4: ldp x22, x21, [sp, #0x40]
  let rb2 : MachineRegs := rb1.writeReg64 .x0 addrCh1
  have hsp2 : rb2.sp = addrStack1Top - 96#64 := by reg_proj [rb2, rb1, hsp]
  mt_apply (wpStop_s1_ldp64_off (i := 49) (pc' := addrStage1 + 0xc8#64)
    (ea := addrStack1Top - 96#64 + 64#64) (ea2 := addrStack1Top - 96#64 + 72#64)
    (off := 64#64) (v1 := s22) (v2 := s21) (rn := .sp) (rt1 := .x22) (rt2 := .x21) (rb := rb2)
    rfl rfl rfl (by decide) (fun _ => by rw [hsp2]; exact stage1_sp_mod16)
    (by reg_proj [hsp2]) (add_off_eq _ _ _ _ rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hF40]; · mt_exact hF40
  mt_splitl [hF48]; · mt_exact hF48
  mt_intro ⟨hR, ⟨hF40, hF48⟩⟩
  -- +0xc8: ldp x24, x23, [sp, #0x30]
  let rb3 : MachineRegs := (rb2.writeReg64 .x22 s22).writeReg64 .x21 s21
  have hsp3 : rb3.sp = addrStack1Top - 96#64 := by reg_proj [rb3, hsp2]
  mt_apply (wpStop_s1_ldp64_off (i := 50) (pc' := addrStage1 + 0xcc#64)
    (ea := addrStack1Top - 96#64 + 48#64) (ea2 := addrStack1Top - 96#64 + 56#64)
    (off := 48#64) (v1 := s24) (v2 := s23) (rn := .sp) (rt1 := .x24) (rt2 := .x23) (rb := rb3)
    rfl rfl rfl (by decide) (fun _ => by rw [hsp3]; exact stage1_sp_mod16)
    (by reg_proj [hsp3]) (add_off_eq _ _ _ _ rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hF30]; · mt_exact hF30
  mt_splitl [hF38]; · mt_exact hF38
  mt_intro ⟨hR, ⟨hF30, hF38⟩⟩
  -- +0xcc: ldp x26, x25, [sp, #0x20]
  let rb4 : MachineRegs := (rb3.writeReg64 .x24 s24).writeReg64 .x23 s23
  have hsp4 : rb4.sp = addrStack1Top - 96#64 := by reg_proj [rb4, hsp3]
  mt_apply (wpStop_s1_ldp64_off (i := 51) (pc' := addrStage1 + 0xd0#64)
    (ea := addrStack1Top - 96#64 + 32#64) (ea2 := addrStack1Top - 96#64 + 40#64)
    (off := 32#64) (v1 := s26) (v2 := s25) (rn := .sp) (rt1 := .x26) (rt2 := .x25) (rb := rb4)
    rfl rfl rfl (by decide) (fun _ => by rw [hsp4]; exact stage1_sp_mod16)
    (by reg_proj [hsp4]) (add_off_eq _ _ _ _ rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hF20]; · mt_exact hF20
  mt_splitl [hF28]; · mt_exact hF28
  mt_intro ⟨hR, ⟨hF20, hF28⟩⟩
  -- +0xd0: ldp x28, x27, [sp, #0x10]
  let rb5 : MachineRegs := (rb4.writeReg64 .x26 s26).writeReg64 .x25 s25
  have hsp5 : rb5.sp = addrStack1Top - 96#64 := by reg_proj [rb5, hsp4]
  mt_apply (wpStop_s1_ldp64_off (i := 52) (pc' := addrStage1 + 0xd4#64)
    (ea := addrStack1Top - 96#64 + 16#64) (ea2 := addrStack1Top - 96#64 + 24#64)
    (off := 16#64) (v1 := s28) (v2 := s27) (rn := .sp) (rt1 := .x28) (rt2 := .x27) (rb := rb5)
    rfl rfl rfl (by decide) (fun _ => by rw [hsp5]; exact stage1_sp_mod16)
    (by reg_proj [hsp5]) (add_off_eq _ _ _ _ rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hF10]; · mt_exact hF10
  mt_splitl [hF18]; · mt_exact hF18
  mt_intro ⟨hR, ⟨hF10, hF18⟩⟩
  -- +0xd4: ldr x30, [sp], #0x60
  let rb6 : MachineRegs := (rb5.writeReg64 .x28 s28).writeReg64 .x27 s27
  have hsp6 : rb6.sp = addrStack1Top - 96#64 := by reg_proj [rb6, hsp5]
  mt_apply (wpStop_s1_ldr64_postIdx (i := 53) (pc' := addrStage1 + 0xd8#64)
    (ea := addrStack1Top - 96#64) (off := 96#64) (v := s30) (rt := .x30) (rb := rb6)
    rfl rfl rfl (by decide) (by rw [hsp6]; exact stage1_sp_mod16) hsp6)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hF0]; · mt_exact hF0
  mt_intro ⟨hR, _⟩
  -- +0xd8: b mt_chan_close
  let rbTail : MachineRegs := (rb6.writeReg64 .sp (addrStack1Top - 96#64 + 96#64)).writeReg64 .x30 s30
  mt_apply (wpStop_s1_b (i := 54) (dest := addrChanClose) (rb := rbTail) rfl rfl (by decide) rfl)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- Pack top 32 bytes `[addrStack1Top - 32 .. addrStack1Top)` for `mt_chan_close`
  have hspTail : rbTail.sp = addrStack1Top := by reg_proj [rbTail]; decide
  have hx0Tail : rbTail.x0 = addrCh1 := by reg_proj [rbTail, rb6, rb5, rb4, rb3, rb2]
  have hx30Tail : rbTail.x30 = s30 := by reg_proj [rbTail]
  have hpack32 : iprop(ptsTo64 (Extra := Extra) (addrStack1Top - 96#64 + 64#64) (.own 1) s22 ∗
        ptsTo64 (addrStack1Top - 96#64 + 72#64) (.own 1) s21 ∗
        ptsTo64 (addrStack1Top - 96#64 + 80#64) (.own 1) s20 ∗
        ptsTo64 (addrStack1Top - 96#64 + 88#64) (.own 1) s19) ⊢
      ptsToBytes (rbTail.sp - 32#64) (.own 1)
        (leBytes64 s22 ++ leBytes64 s21 ++ leBytes64 s20 ++ leBytes64 s19) := by
    rw [hspTail, show addrStack1Top - 32#64 = addrStack1Top - 96#64 + 64#64 by decide,
        ptsToBytes_append _ _ (leBytes64 s22 ++ leBytes64 s21 ++ leBytes64 s20) (leBytes64 s19) (by simp [leBytes64]),
        ptsToBytes_append _ _ (leBytes64 s22 ++ leBytes64 s21) (leBytes64 s20) (by simp [leBytes64]),
        ptsToBytes_append _ _ (leBytes64 s22) (leBytes64 s21) (by simp [leBytes64]),
        show (leBytes64 s22).length = 8 by simp [leBytes64],
        show (leBytes64 s22 ++ leBytes64 s21).length = 16 by simp [leBytes64],
        show (leBytes64 s22 ++ leBytes64 s21 ++ leBytes64 s20).length = 24 by simp [leBytes64],
        add_off_eq _ 64#64 8#64 72#64 rfl, add_off_eq _ 64#64 16#64 80#64 rfl,
        add_off_eq _ 64#64 24#64 88#64 rfl,
        ptsToBytes_leBytes64_eq, ptsToBytes_leBytes64_eq, ptsToBytes_leBytes64_eq, ptsToBytes_leBytes64_eq]
    mt_start as ⟨h1, ⟨h2, ⟨h3, h4⟩⟩⟩
    mt_splitl [h1, h2, h3]
    · mt_splitl [h1, h2]
      · mt_splitl [h1]; · mt_exact h1
        mt_exact h2
      mt_exact h3
    mt_exact h4
  mt_apply (entails_cut_pipe hpack32)
  mt_splitl [hF40, hF48, hF50, hF58]
  · mt_splitl [hF40]; · mt_exact hF40
    mt_splitl [hF48]; · mt_exact hF48
    mt_splitl [hF50]; · mt_exact hF50
    mt_exact hF58
  mt_intro hStk32
  mt_apply (rt.chan_close_spec (stop := stop) (tid := tid)
    (N_mu := nCh1Mu) (N_seq := nCh1Seq) (E := ⊤)
    (pc := addrChanClose) (ch := addrCh1) (buf := addrCh1Buf) (cap := 4)
    (UserGhost := pipeUserGhost (Extra := Extra) addrWork data true γs1 γr1)
    (P_in := ghostHalf (Extra := Extra) γs1 (numChunks data.length))
    (P_out := iprop(emp))
    (F := iprop(∀ rb' : MachineRegs, (regsOwnAt tid rb' ∗ erasedTrace) -∗ wpStop Program.pureMem stop tid ⊤ s30))
    (stkBs := leBytes64 s22 ++ leBytes64 s21 ++ leBytes64 s20 ++ leBytes64 s19)
    (rb := rbTail) (r := r)
    rfl (Namespace.sub_top _) (Namespace.sub_top _) (by rw [hspTail]; exact stage1_top_mod16)
    hx0Tail (by simp [leBytes64])
    (fun q closed => pipeUserGhost_close_upd ⊤ addrWork data true γs1 γr1 q closed))
  mt_splitl []; · mt_exact hRt
  mt_splitl []; · mt_exact hCh1
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hStk32]; · mt_exact hStk32
  mt_splitl [hGn]; · mt_exact hGn
  mt_splitl [hK]; · mt_exact hK
  mt_intro %rb' %_hp %stk' %_hstk hR' _ _ _ hK'
  rw [hx30Tail]
  mt_specialize hK' with %rb'
  mt_apply hK'
  mt_splitl [hR']; · mt_exact hR'
  mt_exact hEr

omit [InConstG Extra (GhostVarUR Nat)] in
/-- Loop stage 1 (`+0x3c..+0x6c`): compute `clen = min 256 (len - k*256)`, skip empty-chunk jump,
    and set up `x9/x10/x8/x20/x28` for the byte-copy loop. -/
private theorem stage1_loop_setup {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {data : List (BitVec 8)} {k : Nat} {rb : MachineRegs}
    (_hdata_le : data.length ≤ 65536) (hk : k < numChunks data.length)
    (hsp : rb.sp = addrStack1Top - 96#64)
    (hx19 : rb.x19 = addrCh1)
    (hx21 : rb.x21 = BitVec.ofNat 64 data.length)
    (hx22 : rb.x22 = 0#64 - BitVec.ofNat 64 (k * 256))
    (hx23 : rb.x23 = addrWork)
    (hx24 : rb.x24 = addrData + BitVec.ofNat 64 (k * 256))
    (hx25 : rb.x25 = BitVec.ofNat 64 (k * 256 + 256))
    (hx26 : rb.x26 = addrWork + BitVec.ofNat 64 (k * 256))
    (hx27 : rb.x27 = BitVec.ofNat 64 (k * 256)) :
    iprop(codeWords (Extra := Extra) addrStage1 stage1Words ∗ erasedTrace ∗
          regsOwnAt tid rb ∗
          (∀ rbCp : MachineRegs,
            ⌜rbCp.sp = addrStack1Top - 96#64 ∧
             rbCp.x8 = BitVec.ofNat 64 (chunkAt data k).length ∧
             rbCp.x9 = addrData + BitVec.ofNat 64 (k * 256) ∧
             rbCp.x10 = addrWork + BitVec.ofNat 64 (k * 256) ∧
             rbCp.x19 = addrCh1 ∧
             rbCp.x20 = BitVec.ofNat 64 (chunkAt data k).length ∧
             rbCp.x21 = BitVec.ofNat 64 data.length ∧
             rbCp.x22 = 0#64 - BitVec.ofNat 64 (k * 256) ∧
             rbCp.x23 = addrWork ∧
             rbCp.x24 = addrData + BitVec.ofNat 64 (k * 256) ∧
             rbCp.x25 = BitVec.ofNat 64 (k * 256 + 256) ∧
             rbCp.x26 = addrWork + BitVec.ofNat 64 (k * 256) ∧
             rbCp.x27 = BitVec.ofNat 64 (k * 256) ∧
             rbCp.x28 = BitVec.ofNat 64 (k * 256 + 256)⌝ -∗
            regsOwnAt tid rbCp -∗
            wpStop Program.pureMem stop tid ⊤ (addrStage1 + 0x6c#64))) ⊢
      wpStop Program.pureMem stop tid ⊤ (addrStage1 + 0x3c#64) := by
  let clen := (chunkAt data k).length
  have hk_off : k * 256 < data.length := (lt_numChunks_iff data.length k).mp hk
  have hclen_eq : clen = min 256 (data.length - k * 256) := chunkAt_length data k
  have hclen_pos : 0 < clen := chunkAt_pos hk
  have hend1 : (if decide (BitVec.ofNat 64 data.length < BitVec.ofNat 64 (k * 256 + 256))
      then BitVec.ofNat 64 data.length else BitVec.ofNat 64 (k * 256 + 256)) =
      BitVec.ofNat 64 (k * 256 + clen) := by
    have hlt_iff : (BitVec.ofNat 64 data.length < BitVec.ofNat 64 (k * 256 + 256)) ↔
        data.length < k * 256 + 256 := by
      simp only [BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : data.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k * 256 + 256 < 2 ^ 64)]
    by_cases hlt : data.length < k * 256 + 256
    · simp only [decide_eq_true (hlt_iff.mpr hlt), ↓reduceIte]; exact congrArg (BitVec.ofNat 64) (by omega)
    · simp only [decide_eq_false (mt hlt_iff.mp hlt), Bool.false_eq_true, ↓reduceIte]; exact congrArg (BitVec.ofNat 64) (by omega)
  have hcl_sub : BitVec.ofNat 64 (k * 256 + clen) + (0#64 - BitVec.ofNat 64 (k * 256)) =
      BitVec.ofNat 64 clen := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k * 256 + clen < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : k * 256 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : clen < 2 ^ 64)]
    omega
  have hhi_cl : (if decide ((1#12 : BitVec 12).zeroExtend 64 < BitVec.ofNat 64 clen)
      then BitVec.ofNat 64 clen else 1#64) = BitVec.ofNat 64 clen := by
    have hgt : ((1#12 : BitVec 12).zeroExtend 64 < BitVec.ofNat 64 clen) ↔ 1 < clen := by
      simp only [BitVec.lt_def, show ((1#12 : BitVec 12).zeroExtend 64).toNat = 1 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : clen < 2 ^ 64)]
    by_cases h1 : 1 < clen
    · simp only [decide_eq_true (hgt.mpr h1), ↓reduceIte]
    · have hcl1 : clen = 1 := by omega
      rw [hcl1]; rfl
  have hend2 : (if decide (BitVec.ofNat 64 (k * 256 + 256) < BitVec.ofNat 64 data.length)
      then BitVec.ofNat 64 (k * 256 + 256) else BitVec.ofNat 64 data.length) =
      BitVec.ofNat 64 (k * 256 + clen) := by
    have hlt_iff : (BitVec.ofNat 64 (k * 256 + 256) < BitVec.ofNat 64 data.length) ↔
        k * 256 + 256 < data.length := by
      simp only [BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : data.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k * 256 + 256 < 2 ^ 64)]
    by_cases hlt : k * 256 + 256 < data.length
    · simp only [decide_eq_true (hlt_iff.mpr hlt), ↓reduceIte]; exact congrArg (BitVec.ofNat 64) (by omega)
    · simp only [decide_eq_false (mt hlt_iff.mp hlt), Bool.false_eq_true, ↓reduceIte]; exact congrArg (BitVec.ofNat 64) (by omega)
  have hx20_sub : BitVec.ofNat 64 (k * 256 + clen) - BitVec.ofNat 64 (k * 256) =
      BitVec.ofNat 64 clen := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k * 256 + clen < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : k * 256 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : clen < 2 ^ 64)]
    omega
  have hneq_end : Arm64.ConditionHolds .EQ
      (AtomSep.subPState (BitVec.ofNat 64 (k * 256 + clen)) (BitVec.ofNat 64 (k * 256))) = false := by
    rw [AtomSep.conditionHolds_EQ_subPState]
    apply beq_false_of_ne; intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, hCont⟩⟩⟩
  -- +0x3c: cmp x21, x25
  let r1 : MachineRegs := rb.setPState (AtomSep.subPState (BitVec.ofNat 64 data.length) (BitVec.ofNat 64 (k * 256 + 256)))
  mt_apply (wpStop_s1_pure (i := 15) (pc' := addrStage1 + 0x40#64) (rb := rb) (rb' := r1)
    rfl rfl (s1_eval_cmp64 .x21 .x25 (by decide) rfl (by reg_proj [hx21]) (by reg_proj [hx25])))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x40: add x28, x27, #0x100
  let r2 : MachineRegs := r1.writeReg64 .x28 (BitVec.ofNat 64 (k * 256 + 256))
  mt_apply (wpStop_s1_pure (i := 16) (pc' := addrStage1 + 0x44#64) (rb := r1) (rb' := r2)
    rfl rfl (s1_eval_addImm64 .x27 0x100#12 (a := BitVec.ofNat 64 (k * 256)) (by decide) rfl
      (by reg_proj [r1, hx27])
      (by change BitVec.ofNat 64 (k * 256) + BitVec.ofNat 64 256 = _; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat])))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x44: csel x8, x21, x25, cc
  let r3 : MachineRegs := r2.writeReg64 .x8 (BitVec.ofNat 64 (k * 256 + clen))
  mt_apply (wpStop_s1_pure (i := 17) (pc' := addrStage1 + 0x48#64) (rb := r2) (rb' := r3)
    rfl rfl (s1_eval_csel64_CC .x21 .x25 (by decide) rfl
      (by reg_proj [r2, r1]) (by reg_proj [r2, r1, hx21]) (by reg_proj [r2, r1, hx25]) hend1))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x48: add x8, x8, x22
  let r4 : MachineRegs := r3.writeReg64 .x8 (BitVec.ofNat 64 clen)
  mt_apply (wpStop_s1_pure (i := 18) (pc' := addrStage1 + 0x4c#64) (rb := r3) (rb' := r4)
    rfl rfl (s1_eval_addReg64 .x8 .x22 (by decide) rfl
      (by reg_proj [r3]) (by reg_proj [r3, r2, r1, hx22]) hcl_sub))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x4c: cmp x8, #1
  let r5 : MachineRegs := r4.setPState (AtomSep.subPState (BitVec.ofNat 64 clen) ((1#12 : BitVec 12).zeroExtend 64))
  mt_apply (wpStop_s1_pure (i := 19) (pc' := addrStage1 + 0x50#64) (rb := r4) (rb' := r5)
    rfl rfl (s1_eval_cmpImm64 .x8 1#12 (by decide) rfl (by reg_proj [r4])))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x50: csinc x8, x8, xzr, hi
  let r6 : MachineRegs := r5.writeReg64 .x8 (BitVec.ofNat 64 clen)
  mt_apply (wpStop_s1_pure (i := 20) (pc' := addrStage1 + 0x54#64) (rb := r5) (rb' := r6)
    rfl rfl (s1_eval_csinc64_HI .x8 (by decide) rfl (by reg_proj [r5]) (by reg_proj [r5, r4]) hhi_cl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x54: cmp x28, x21
  let r7 : MachineRegs := r6.setPState (AtomSep.subPState (BitVec.ofNat 64 (k * 256 + 256)) (BitVec.ofNat 64 data.length))
  mt_apply (wpStop_s1_pure (i := 21) (pc' := addrStage1 + 0x58#64) (rb := r6) (rb' := r7)
    rfl rfl (s1_eval_cmp64 .x28 .x21 (by decide) rfl
      (by reg_proj [r6, r5, r4, r3, r2]) (by reg_proj [r6, r5, r4, r3, r2, r1, hx21])))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x58: csel x9, x28, x21, cc
  let r8 : MachineRegs := r7.writeReg64 .x9 (BitVec.ofNat 64 (k * 256 + clen))
  mt_apply (wpStop_s1_pure (i := 22) (pc' := addrStage1 + 0x5c#64) (rb := r7) (rb' := r8)
    rfl rfl (s1_eval_csel64_CC .x28 .x21 (by decide) rfl
      (by reg_proj [r7]) (by reg_proj [r7, r6, r5, r4, r3, r2]) (by reg_proj [r7, r6, r5, r4, r3, r2, r1, hx21]) hend2))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x5c: subs x20, x9, x27
  let r9 : MachineRegs := (r8.writeReg64 .x20 (BitVec.ofNat 64 clen)).setPState
    (AtomSep.subPState (BitVec.ofNat 64 (k * 256 + clen)) (BitVec.ofNat 64 (k * 256)))
  mt_apply (wpStop_s1_pure (i := 23) (pc' := addrStage1 + 0x60#64) (rb := r8) (rb' := r9)
    rfl rfl (s1_eval_subs64 .x9 .x27 (by decide) rfl
      (by reg_proj [r8]) (by reg_proj [r8, r7, r6, r5, r4, r3, r2, r1, hx27]) hx20_sub))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x60: b.eq +0x7c (not taken)
  mt_apply (wpStop_s1_pure (i := 24) (pc' := addrStage1 + 0x64#64) (rb := r9) (rb' := r9)
    rfl rfl (s1_eval_bcond .EQ 0x1c#64 false (by decide)
      (by rw [show r9.pstate = _ from rfl]; exact hneq_end) rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x64: mov x9, x24
  let r10 : MachineRegs := r9.writeReg64 .x9 (addrData + BitVec.ofNat 64 (k * 256))
  mt_apply (wpStop_s1_pure (i := 25) (pc' := addrStage1 + 0x68#64) (rb := r9) (rb' := r10)
    rfl rfl (s1_eval_mov64 .x24 (by decide) rfl (by reg_proj [r9, r8, r7, r6, r5, r4, r3, r2, r1, hx24])))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x68: mov x10, x26
  let rbCp : MachineRegs := r10.writeReg64 .x10 (addrWork + BitVec.ofNat 64 (k * 256))
  mt_apply (wpStop_s1_pure (i := 26) (pc' := addrStage1 + 0x6c#64) (rb := r10) (rb' := rbCp)
    rfl rfl (s1_eval_mov64 .x26 (by decide) rfl (by reg_proj [r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, hx26])))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  have hP : rbCp.sp = addrStack1Top - 96#64 ∧
      rbCp.x8 = BitVec.ofNat 64 clen ∧
      rbCp.x9 = addrData + BitVec.ofNat 64 (k * 256) ∧
      rbCp.x10 = addrWork + BitVec.ofNat 64 (k * 256) ∧
      rbCp.x19 = addrCh1 ∧
      rbCp.x20 = BitVec.ofNat 64 clen ∧
      rbCp.x21 = BitVec.ofNat 64 data.length ∧
      rbCp.x22 = 0#64 - BitVec.ofNat 64 (k * 256) ∧
      rbCp.x23 = addrWork ∧
      rbCp.x24 = addrData + BitVec.ofNat 64 (k * 256) ∧
      rbCp.x25 = BitVec.ofNat 64 (k * 256 + 256) ∧
      rbCp.x26 = addrWork + BitVec.ofNat 64 (k * 256) ∧
      rbCp.x27 = BitVec.ofNat 64 (k * 256) ∧
      rbCp.x28 = BitVec.ofNat 64 (k * 256 + 256) :=
    ⟨by reg_proj [rbCp, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, hsp],
     by reg_proj [rbCp, r10, r9, r8, r7, r6],
     by reg_proj [rbCp, r10],
     by reg_proj [rbCp],
     by reg_proj [rbCp, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, hx19],
     by reg_proj [rbCp, r10, r9],
     by reg_proj [rbCp, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, hx21],
     by reg_proj [rbCp, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, hx22],
     by reg_proj [rbCp, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, hx23],
     by reg_proj [rbCp, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, hx24],
     by reg_proj [rbCp, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, hx25],
     by reg_proj [rbCp, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, hx26],
     by reg_proj [rbCp, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, hx27],
     by reg_proj [rbCp, r10, r9, r8, r7, r6, r5, r4, r3, r2]⟩
  mt_apply (intro_pure_hyp (Extra := Extra) hP)
  mt_intro hPure
  mt_specialize hCont with %rbCp hPure hR
  mt_exact hCont

/-- Loop stage 2 (`+0x6c..+0x9c`): copy chunk `k` into `g_work`, reverse in-place, and send on `g_ch1`. -/
private theorem stage1_loop_body {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {data workChunk scratch64 : List (BitVec 8)} {γs1 γr1 : Iris.GName}
    {k : Nat} {rbCp : MachineRegs} {r : ExclRes}
    (_hdata_le : data.length ≤ 65536) (hk : k < numChunks data.length)
    (hwc_len : workChunk.length = (chunkAt data k).length)
    (hscr_len : scratch64.length = 64)
    (hsp : rbCp.sp = addrStack1Top - 96#64)
    (hx8 : rbCp.x8 = BitVec.ofNat 64 (chunkAt data k).length)
    (hx9 : rbCp.x9 = addrData + BitVec.ofNat 64 (k * 256))
    (hx10 : rbCp.x10 = addrWork + BitVec.ofNat 64 (k * 256))
    (hx19 : rbCp.x19 = addrCh1)
    (hx20 : rbCp.x20 = BitVec.ofNat 64 (chunkAt data k).length)
    (hx21 : rbCp.x21 = BitVec.ofNat 64 data.length)
    (hx22 : rbCp.x22 = 0#64 - BitVec.ofNat 64 (k * 256))
    (hx23 : rbCp.x23 = addrWork)
    (hx24 : rbCp.x24 = addrData + BitVec.ofNat 64 (k * 256))
    (hx25 : rbCp.x25 = BitVec.ofNat 64 (k * 256 + 256))
    (hx26 : rbCp.x26 = addrWork + BitVec.ofNat 64 (k * 256))
    (hx27 : rbCp.x27 = BitVec.ofNat 64 (k * 256))
    (hx28 : rbCp.x28 = BitVec.ofNat 64 (k * 256 + 256)) :
    iprop(Stage1Ctx rt data γs1 γr1 ∗
          regsOwnAt tid rbCp ∗ exclMonAt tid r ∗
          ghostHalf (Extra := Extra) γs1 k ∗
          ptsToBytes (addrData + BitVec.ofNat 64 (k * 256)) (.own (Iris.Qp.half 1)) (chunkAt data k) ∗
          ptsToBytes (addrWork + BitVec.ofNat 64 (k * 256)) (.own 1) workChunk ∗
          ptsToBytes (addrStack1Top - 96#64 - 64#64) (.own 1) scratch64 ∗
          (∀ (rbS : MachineRegs) (scr' : List (BitVec 8)),
            ⌜rbS.sp = addrStack1Top - 96#64 ∧
             rbS.x19 = addrCh1 ∧
             rbS.x21 = BitVec.ofNat 64 data.length ∧
             rbS.x22 = 0#64 - BitVec.ofNat 64 (k * 256) ∧
             rbS.x23 = addrWork ∧
             rbS.x24 = addrData + BitVec.ofNat 64 (k * 256) ∧
             rbS.x25 = BitVec.ofNat 64 (k * 256 + 256) ∧
             rbS.x26 = addrWork + BitVec.ofNat 64 (k * 256) ∧
             rbS.x28 = BitVec.ofNat 64 (k * 256 + 256) ∧
             scr'.length = 64⌝ -∗
            regsOwnAt tid rbS -∗ exclMonAt tid none -∗
            ptsToBytes (addrStack1Top - 96#64 - 64#64) (.own 1) scr' -∗
            ghostHalf (Extra := Extra) γs1 (k + 1) -∗
            wpStop Program.pureMem stop tid ⊤ (addrStage1 + 0x9c#64))) ⊢
      wpStop Program.pureMem stop tid ⊤ (addrStage1 + 0x6c#64) := by
  let clen := (chunkAt data k).length
  have hclen_eq : clen = min 256 (data.length - k * 256) := chunkAt_length data k
  have hclen_pos : 0 < clen := chunkAt_pos hk
  unfold Stage1Ctx
  mt_start as ⟨⟨#hCode, ⟨#hRt, ⟨#hRev, ⟨#hCh1, #hEr⟩⟩⟩⟩, ⟨hR, ⟨hEx, ⟨hGk, ⟨hDataC, ⟨hWorkC, ⟨hScr, hCont⟩⟩⟩⟩⟩⟩⟩
  -- +0x6c..+0x78: extract 4 copy-loop code words & run `copy_bytes_loop_spec`
  have hcp0 := codeWords_lookup (Extra := Extra) (pc := addrStage1) (addr := addrStage1 + 0x6c#64) (ws := stage1Words) 27 rfl rfl
  have hcp1 := codeWords_lookup (Extra := Extra) (pc := addrStage1) (addr := addrStage1 + 0x6c#64 + 4#64) (ws := stage1Words) 28 rfl rfl
  have hcp2 := codeWords_lookup (Extra := Extra) (pc := addrStage1) (addr := addrStage1 + 0x6c#64 + 8#64) (ws := stage1Words) 29 rfl rfl
  have hcp3 := codeWords_lookup (Extra := Extra) (pc := addrStage1) (addr := addrStage1 + 0x6c#64 + 12#64) (ws := stage1Words) 30 rfl rfl
  mt_apply (entails_cut_pipe hcp0); mt_splitl []; · mt_exact hCode
  mt_intro #hCp0
  mt_apply (entails_cut_pipe hcp1); mt_splitl []; · mt_exact hCode
  mt_intro #hCp1
  mt_apply (entails_cut_pipe hcp2); mt_splitl []; · mt_exact hCode
  mt_intro #hCp2
  mt_apply (entails_cut_pipe hcp3); mt_splitl []; · mt_exact hCode
  mt_intro #hCp3
  mt_apply (copy_bytes_loop_spec (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (tid := tid) (E := ⊤) (loopPc := addrStage1 + 0x6c#64)
    (wLdr := 0x3840152b#32) (wSub := 0xf1000508#32) (wStr := 0x3800154b#32) (wBne := 0x54ffffa1#32)
    (rSrc := .x9) (rDst := .x10) (rCnt := .x8) (rTmp := .x11)
    (src := addrData + BitVec.ofNat 64 (k * 256)) (dst := addrWork + BitVec.ofNat 64 (k * 256))
    (dq := .own (Iris.Qp.half 1)) (srcBs := chunkAt data k) (dstBs := workChunk) (rb := rbCp) (r := r)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hclen_pos hwc_len.symm (by omega)
    (by reg_proj [hx9]) (by reg_proj [hx10]) (by reg_proj [hx8]))
  mt_splitl []; · mt_exact hCp0
  mt_splitl []; · mt_exact hCp1
  mt_splitl []; · mt_exact hCp2
  mt_splitl []; · mt_exact hCp3
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hDataC]; · mt_exact hDataC
  mt_splitl [hWorkC]; · mt_exact hWorkC
  mt_intro %rbC %hpC hR hEx _ hWorkC
  rw [show addrStage1 + 0x6c#64 + 16#64 = addrStage1 + 0x7c#64 from rfl]
  have hc_sp  : rbC.sp  = addrStack1Top - 96#64 := hpC.2.2.2.2.2.2.2.2.2.2.2.2.trans hsp
  have hc_x19 : rbC.x19 = addrCh1 := hpC.1.trans hx19
  have hc_x20 : rbC.x20 = BitVec.ofNat 64 clen := hpC.2.1.trans hx20
  have hc_x21 : rbC.x21 = BitVec.ofNat 64 data.length := hpC.2.2.1.trans hx21
  have hc_x22 : rbC.x22 = 0#64 - BitVec.ofNat 64 (k * 256) := hpC.2.2.2.1.trans hx22
  have hc_x23 : rbC.x23 = addrWork := hpC.2.2.2.2.1.trans hx23
  have hc_x24 : rbC.x24 = addrData + BitVec.ofNat 64 (k * 256) := hpC.2.2.2.2.2.1.trans hx24
  have hc_x25 : rbC.x25 = BitVec.ofNat 64 (k * 256 + 256) := hpC.2.2.2.2.2.2.1.trans hx25
  have hc_x26 : rbC.x26 = addrWork + BitVec.ofNat 64 (k * 256) := hpC.2.2.2.2.2.2.2.1.trans hx26
  have hc_x27 : rbC.x27 = BitVec.ofNat 64 (k * 256) := hpC.2.2.2.2.2.2.2.2.1.trans hx27
  have hc_x28 : rbC.x28 = BitVec.ofNat 64 (k * 256 + 256) := hpC.2.2.2.2.2.2.2.2.2.1.trans hx28
  -- +0x7c: add x0, x23, x27
  let rbRev1 : MachineRegs := rbC.writeReg64 .x0 (addrWork + BitVec.ofNat 64 (k * 256))
  mt_apply (wpStop_s1_pure (i := 31) (pc' := addrStage1 + 0x80#64) (rb := rbC) (rb' := rbRev1)
    rfl rfl (s1_eval_addReg64 .x23 .x27 (by decide) rfl (by reg_proj [hc_x23]) (by reg_proj [hc_x27]) rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x80: mov x1, x20
  let rbRev2 : MachineRegs := rbRev1.writeReg64 .x1 (BitVec.ofNat 64 clen)
  mt_apply (wpStop_s1_pure (i := 32) (pc' := addrStage1 + 0x84#64) (rb := rbRev1) (rb' := rbRev2)
    rfl rfl (s1_eval_mov64 .x20 (by decide) rfl (by reg_proj [rbRev1, hc_x20])))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x84: bl reverse_bytes
  mt_apply (wpStop_s1_bl (i := 33) (dest := addrRevBytes) (retAddr := addrStage1 + 0x88#64)
    (rb := rbRev2) rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  let rbRevCall : MachineRegs := rbRev2.writeReg64 .x30 (addrStage1 + 0x88#64)
  mt_apply (reverse_bytes_spec (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (tid := tid) (E := ⊤) (fnAddr := addrRevBytes) (p := addrWork + BitVec.ofNat 64 (k * 256))
    (bs := chunkAt data k) (rb := rbRevCall) (r := none) (by decide)
    (by reg_proj [rbRevCall, rbRev2, rbRev1]) (by reg_proj [rbRevCall, rbRev2, clen]) (by omega))
  mt_splitl []; · mt_exact hRev
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hWorkC]; · mt_exact hWorkC
  mt_intro %rbR %rR %hpR hR hEx hWorkC
  rw [show rbRevCall.x30 = addrStage1 + 0x88#64 by reg_proj [rbRevCall]]
  have hr_sp  : rbR.sp  = addrStack1Top - 96#64 := hpR.2.2.2.2.2.2.2.2.2.2.2.2.trans (by reg_proj [rbRevCall, rbRev2, rbRev1, hc_sp])
  have hr_x19 : rbR.x19 = addrCh1 := hpR.1.trans (by reg_proj [rbRevCall, rbRev2, rbRev1, hc_x19])
  have hr_x20 : rbR.x20 = BitVec.ofNat 64 clen := hpR.2.1.trans (by reg_proj [rbRevCall, rbRev2, rbRev1, hc_x20])
  have hr_x21 : rbR.x21 = BitVec.ofNat 64 data.length := hpR.2.2.1.trans (by reg_proj [rbRevCall, rbRev2, rbRev1, hc_x21])
  have hr_x22 : rbR.x22 = 0#64 - BitVec.ofNat 64 (k * 256) := hpR.2.2.2.1.trans (by reg_proj [rbRevCall, rbRev2, rbRev1, hc_x22])
  have hr_x23 : rbR.x23 = addrWork := hpR.2.2.2.2.1.trans (by reg_proj [rbRevCall, rbRev2, rbRev1, hc_x23])
  have hr_x24 : rbR.x24 = addrData + BitVec.ofNat 64 (k * 256) := hpR.2.2.2.2.2.1.trans (by reg_proj [rbRevCall, rbRev2, rbRev1, hc_x24])
  have hr_x25 : rbR.x25 = BitVec.ofNat 64 (k * 256 + 256) := hpR.2.2.2.2.2.2.1.trans (by reg_proj [rbRevCall, rbRev2, rbRev1, hc_x25])
  have hr_x26 : rbR.x26 = addrWork + BitVec.ofNat 64 (k * 256) := hpR.2.2.2.2.2.2.2.1.trans (by reg_proj [rbRevCall, rbRev2, rbRev1, hc_x26])
  have hr_x27 : rbR.x27 = BitVec.ofNat 64 (k * 256) := hpR.2.2.2.2.2.2.2.2.1.trans (by reg_proj [rbRevCall, rbRev2, rbRev1, hc_x27])
  have hr_x28 : rbR.x28 = BitVec.ofNat 64 (k * 256 + 256) := hpR.2.2.2.2.2.2.2.2.2.1.trans (by reg_proj [rbRevCall, rbRev2, rbRev1, hc_x28])
  -- +0x88..+0x98: mt_chan_send(&g_ch1, work + k*256, clen, 0)
  let rbS1 : MachineRegs := rbR.writeReg64 .x1 (addrWork + BitVec.ofNat 64 (k * 256))
  mt_apply (wpStop_s1_pure (i := 34) (pc' := addrStage1 + 0x8c#64) (rb := rbR) (rb' := rbS1)
    rfl rfl (s1_eval_addReg64 .x23 .x27 (by decide) rfl (by reg_proj [hr_x23]) (by reg_proj [hr_x27]) rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  let rbS2 : MachineRegs := rbS1.writeReg64 .x0 addrCh1
  mt_apply (wpStop_s1_pure (i := 35) (pc' := addrStage1 + 0x90#64) (rb := rbS1) (rb' := rbS2)
    rfl rfl (s1_eval_mov64 .x19 (by decide) rfl (by reg_proj [rbS1, hr_x19])))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  let rbS3 : MachineRegs := rbS2.writeReg64 .x2 (BitVec.ofNat 64 clen)
  mt_apply (wpStop_s1_pure (i := 36) (pc' := addrStage1 + 0x94#64) (rb := rbS2) (rb' := rbS3)
    rfl rfl (s1_eval_mov64 .x20 (by decide) rfl (by reg_proj [rbS2, rbS1, hr_x20])))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  let rbS4 : MachineRegs := rbS3.writeReg64 .x3 0#64
  mt_apply (wpStop_s1_pure (i := 37) (pc' := addrStage1 + 0x98#64) (rb := rbS3) (rb' := rbS4)
    rfl rfl (s1_eval_mov64 .xzr (by decide) rfl rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  mt_apply (wpStop_s1_bl (i := 38) (dest := addrChanSend) (retAddr := addrStage1 + 0x9c#64)
    (rb := rbS4) rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  let rbSend : MachineRegs := rbS4.writeReg64 .x30 (addrStage1 + 0x9c#64)
  have hspSend : rbSend.sp = addrStack1Top - 96#64 := by reg_proj [rbSend, rbS4, rbS3, rbS2, rbS1, hr_sp]
  mt_apply (rt.chan_send_spec (stop := stop) (tid := tid)
    (N_mu := nCh1Mu) (N_seq := nCh1Seq) (E := ⊤)
    (pc := addrChanSend) (ch := addrCh1) (buf := addrCh1Buf) (cap := 4)
    (msg := chunkMsg addrWork data k)
    (UserGhost := pipeUserGhost (Extra := Extra) addrWork data true γs1 γr1)
    (P_in := iprop(ghostHalf (Extra := Extra) γs1 k ∗
                   ptsToBytes (addrWork + BitVec.ofNat 64 (k * 256)) (.own 1) (chunkAt data k).reverse))
    (P_out := ghostHalf (Extra := Extra) γs1 (k + 1))
    (F := iprop(emp))
    (stkBs := scratch64) (rb := rbSend) (r := rR)
    rfl (Namespace.sub_top _) (Namespace.sub_top _)
    (by rw [hspSend]; exact stage1_sp_mod16)
    (by reg_proj [rbSend, rbS4, rbS3, rbS2])
    (by reg_proj [rbSend, rbS4, rbS3, rbS2, rbS1]; rfl)
    (by reg_proj [rbSend, rbS4, rbS3]; rfl)
    (by reg_proj [rbSend, rbS4]; rfl)
    hscr_len
    (fun q closed _ => pipeUserGhost_send_upd (Extra := Extra) ⊤ addrWork data true γs1 γr1 k hk q closed))
  rw [hspSend]
  mt_splitl []; · mt_exact hRt
  mt_splitl []; · mt_exact hCh1
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hScr]; · mt_exact hScr
  mt_splitl [hGk, hWorkC]
  · mt_splitl [hGk]; · mt_exact hGk
    mt_exact hWorkC
  mt_splitl []; · mt_frame
  mt_intro %rbS %hpS %scr' %hscr' hR hEx hScr hGk1 _
  rw [show rbSend.x30 = addrStage1 + 0x9c#64 by reg_proj [rbSend]]
  have hPS : rbS.sp = addrStack1Top - 96#64 ∧
      rbS.x19 = addrCh1 ∧
      rbS.x21 = BitVec.ofNat 64 data.length ∧
      rbS.x22 = 0#64 - BitVec.ofNat 64 (k * 256) ∧
      rbS.x23 = addrWork ∧
      rbS.x24 = addrData + BitVec.ofNat 64 (k * 256) ∧
      rbS.x25 = BitVec.ofNat 64 (k * 256 + 256) ∧
      rbS.x26 = addrWork + BitVec.ofNat 64 (k * 256) ∧
      rbS.x28 = BitVec.ofNat 64 (k * 256 + 256) ∧
      scr'.length = 64 :=
    ⟨hpS.2.2.2.2.2.2.2.2.2.2.2.2.trans hspSend,
     hpS.1.trans (by reg_proj [rbSend, rbS4, rbS3, rbS2, rbS1, hr_x19]),
     hpS.2.2.1.trans (by reg_proj [rbSend, rbS4, rbS3, rbS2, rbS1, hr_x21]),
     hpS.2.2.2.1.trans (by reg_proj [rbSend, rbS4, rbS3, rbS2, rbS1, hr_x22]),
     hpS.2.2.2.2.1.trans (by reg_proj [rbSend, rbS4, rbS3, rbS2, rbS1, hr_x23]),
     hpS.2.2.2.2.2.1.trans (by reg_proj [rbSend, rbS4, rbS3, rbS2, rbS1, hr_x24]),
     hpS.2.2.2.2.2.2.1.trans (by reg_proj [rbSend, rbS4, rbS3, rbS2, rbS1, hr_x25]),
     hpS.2.2.2.2.2.2.2.1.trans (by reg_proj [rbSend, rbS4, rbS3, rbS2, rbS1, hr_x26]),
     hpS.2.2.2.2.2.2.2.2.2.1.trans (by reg_proj [rbSend, rbS4, rbS3, rbS2, rbS1, hr_x28]),
     hscr'⟩
  mt_apply (intro_pure_hyp (Extra := Extra) hPS)
  mt_intro hPureS
  mt_specialize hCont with %rbS %scr' hPureS hR hEx hScr hGk1
  mt_exact hCont

omit [InConstG Extra (GhostVarUR Nat)] in
/-- Loop stage 3 (`+0x9c..+0xb8`): advance loop registers and branch back to `+0x3c` or fall
    through to epilogue `+0xb8`. -/
private theorem stage1_loop_advance {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {len k : Nat} {rbS : MachineRegs}
    (hlen_le : len ≤ 65536) (hk : k < numChunks len)
    (hsp : rbS.sp = addrStack1Top - 96#64)
    (hx19 : rbS.x19 = addrCh1)
    (hx21 : rbS.x21 = BitVec.ofNat 64 len)
    (hx22 : rbS.x22 = 0#64 - BitVec.ofNat 64 (k * 256))
    (hx23 : rbS.x23 = addrWork)
    (hx24 : rbS.x24 = addrData + BitVec.ofNat 64 (k * 256))
    (hx25 : rbS.x25 = BitVec.ofNat 64 (k * 256 + 256))
    (hx26 : rbS.x26 = addrWork + BitVec.ofNat 64 (k * 256))
    (hx28 : rbS.x28 = BitVec.ofNat 64 (k * 256 + 256)) :
    iprop(codeWords (Extra := Extra) addrStage1 stage1Words ∗ erasedTrace ∗
          regsOwnAt tid rbS ∗
          (∀ rbNext : MachineRegs,
            ⌜rbNext.sp = addrStack1Top - 96#64 ∧
             rbNext.x19 = addrCh1 ∧
             rbNext.x21 = BitVec.ofNat 64 len ∧
             rbNext.x22 = 0#64 - BitVec.ofNat 64 ((k + 1) * 256) ∧
             rbNext.x23 = addrWork ∧
             rbNext.x24 = addrData + BitVec.ofNat 64 ((k + 1) * 256) ∧
             rbNext.x25 = BitVec.ofNat 64 ((k + 1) * 256 + 256) ∧
             rbNext.x26 = addrWork + BitVec.ofNat 64 ((k + 1) * 256) ∧
             rbNext.x27 = BitVec.ofNat 64 ((k + 1) * 256)⌝ -∗
            regsOwnAt tid rbNext -∗
            wpStop Program.pureMem stop tid ⊤
              (if (k + 1) * 256 < len then addrStage1 + 0x3c#64 else addrStage1 + 0xb8#64))) ⊢
      wpStop Program.pureMem stop tid ⊤ (addrStage1 + 0x9c#64) := by
  have hk_off : k * 256 < len := (lt_numChunks_iff len k).mp hk
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, hCont⟩⟩⟩
  -- +0x9c: add x25, x25, #0x100
  let r1 : MachineRegs := rbS.writeReg64 .x25 (BitVec.ofNat 64 ((k + 1) * 256 + 256))
  mt_apply (wpStop_s1_pure (i := 39) (pc' := addrStage1 + 0xa0#64) (rb := rbS) (rb' := r1)
    rfl rfl (s1_eval_addImm64 .x25 0x100#12 (a := BitVec.ofNat 64 (k * 256 + 256))
      (by decide) rfl (by reg_proj [hx25]) (bv_add_imm256_next k)))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0xa0: sub x22, x22, #0x100
  let r2 : MachineRegs := r1.writeReg64 .x22 (0#64 - BitVec.ofNat 64 ((k + 1) * 256))
  mt_apply (wpStop_s1_pure (i := 40) (pc' := addrStage1 + 0xa4#64) (rb := r1) (rb' := r2)
    rfl rfl (s1_eval_subImm64 .x22 0x100#12 (a := 0#64 - BitVec.ofNat 64 (k * 256))
      (by decide) rfl (by reg_proj [r1, hx22]) (bv_sub_zero_chunk256 k)))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0xa4: cmp x28, x21
  let r3 : MachineRegs := r2.setPState (AtomSep.subPState (BitVec.ofNat 64 (k * 256 + 256)) (BitVec.ofNat 64 len))
  mt_apply (wpStop_s1_pure (i := 41) (pc' := addrStage1 + 0xa8#64) (rb := r2) (rb' := r3)
    rfl rfl (s1_eval_cmp64 .x28 .x21 (by decide) rfl (by reg_proj [r2, r1, hx28]) (by reg_proj [r2, r1, hx21])))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0xa8: add x26, x26, #0x100
  let r4 : MachineRegs := r3.writeReg64 .x26 (addrWork + BitVec.ofNat 64 ((k + 1) * 256))
  mt_apply (wpStop_s1_pure (i := 42) (pc' := addrStage1 + 0xac#64) (rb := r3) (rb' := r4)
    rfl rfl (s1_eval_addImm64 .x26 0x100#12 (a := addrWork + BitVec.ofNat 64 (k * 256))
      (by decide) rfl (by reg_proj [r3, r2, r1, hx26]) (bv_add_chunk256 addrWork k)))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0xac: add x24, x24, #0x100
  let r5 : MachineRegs := r4.writeReg64 .x24 (addrData + BitVec.ofNat 64 ((k + 1) * 256))
  mt_apply (wpStop_s1_pure (i := 43) (pc' := addrStage1 + 0xb0#64) (rb := r4) (rb' := r5)
    rfl rfl (s1_eval_addImm64 .x24 0x100#12 (a := addrData + BitVec.ofNat 64 (k * 256))
      (by decide) rfl (by reg_proj [r4, r3, r2, r1, hx24]) (bv_add_chunk256 addrData k)))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0xb0: mov x27, x28
  let rbNext : MachineRegs := r5.writeReg64 .x27 (BitVec.ofNat 64 ((k + 1) * 256))
  mt_apply (wpStop_s1_pure (i := 44) (pc' := addrStage1 + 0xb4#64) (rb := r5) (rb' := rbNext)
    rfl rfl (s1_eval_mov64 .x28 (by decide) rfl
      (by reg_proj [r5, r4, r3, r2, r1, hx28]; exact bv_chunk256_succ k)))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0xb4: b.lo +0x3c
  have hcmp : Arm64.ConditionHolds .CC rbNext.pstate = decide ((k + 1) * 256 < len) := by
    rw [show rbNext.pstate = AtomSep.subPState (BitVec.ofNat 64 (k * 256 + 256)) (BitVec.ofNat 64 len) by
          reg_proj [rbNext, r5, r4, r3],
        AtomSep.conditionHolds_CC_subPState]
    have hiff : (BitVec.ofNat 64 (k * 256 + 256) < BitVec.ofNat 64 len) ↔ (k + 1) * 256 < len := by
      simp only [BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k * 256 + 256 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)]; omega
    exact decide_eq_decide.mpr hiff
  have hpc_next : (if decide ((k + 1) * 256 < len) = true then
      addrStage1 + 0xb4#64 + (-120#64) else addrStage1 + 0xb4#64 + 4#64) =
      (if (k + 1) * 256 < len then addrStage1 + 0x3c#64 else addrStage1 + 0xb8#64) := by
    by_cases h : (k + 1) * 256 < len
    · simp only [h, ↓reduceIte]; rfl
    · simp only [h, ↓reduceIte]; rfl
  mt_apply (wpStop_s1_pure (i := 45)
    (pc' := if (k + 1) * 256 < len then addrStage1 + 0x3c#64 else addrStage1 + 0xb8#64)
    (rb := rbNext) (rb' := rbNext) rfl rfl
    (s1_eval_bcond .CC (-120#64) (decide ((k + 1) * 256 < len)) (by decide) hcmp hpc_next))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  have hPN : rbNext.sp = addrStack1Top - 96#64 ∧
      rbNext.x19 = addrCh1 ∧
      rbNext.x21 = BitVec.ofNat 64 len ∧
      rbNext.x22 = 0#64 - BitVec.ofNat 64 ((k + 1) * 256) ∧
      rbNext.x23 = addrWork ∧
      rbNext.x24 = addrData + BitVec.ofNat 64 ((k + 1) * 256) ∧
      rbNext.x25 = BitVec.ofNat 64 ((k + 1) * 256 + 256) ∧
      rbNext.x26 = addrWork + BitVec.ofNat 64 ((k + 1) * 256) ∧
      rbNext.x27 = BitVec.ofNat 64 ((k + 1) * 256) :=
    ⟨by reg_proj [rbNext, r5, r4, r3, r2, r1, hsp],
     by reg_proj [rbNext, r5, r4, r3, r2, r1, hx19],
     by reg_proj [rbNext, r5, r4, r3, r2, r1, hx21],
     by reg_proj [rbNext, r5, r4, r3, r2],
     by reg_proj [rbNext, r5, r4, r3, r2, r1, hx23],
     by reg_proj [rbNext, r5],
     by reg_proj [rbNext, r5, r4, r3, r2, r1],
     by reg_proj [rbNext, r5, r4],
     by reg_proj [rbNext]⟩
  mt_apply (intro_pure_hyp (Extra := Extra) hPN)
  mt_intro hPureN
  mt_specialize hCont with %rbNext hPureN hR
  mt_exact hCont

/-- Main chunk loop (`+0x3c`): composes `stage1_loop_setup` → `stage1_loop_body` →
    `stage1_loop_advance` by induction on remaining chunks `rem = numChunks data.length - k`. -/
private theorem stage1_loop {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {data : List (BitVec 8)} {γs1 γr1 : Iris.GName}
    {s30 pad s28 s27 s26 s25 s24 s23 s22 s21 s20 s19 : BitVec 64}
    (hdata_le : data.length ≤ 65536) :
    ∀ (rem : Nat) (k : Nat) (workRem scratch64 : List (BitVec 8)) (rb : MachineRegs) (r : ExclRes),
      rem = numChunks data.length - k →
      k < numChunks data.length →
      workRem.length = data.length - k * 256 →
      scratch64.length = 64 →
      rb.sp = addrStack1Top - 96#64 →
      rb.x19 = addrCh1 →
      rb.x21 = BitVec.ofNat 64 data.length →
      rb.x22 = 0#64 - BitVec.ofNat 64 (k * 256) →
      rb.x23 = addrWork →
      rb.x24 = addrData + BitVec.ofNat 64 (k * 256) →
      rb.x25 = BitVec.ofNat 64 (k * 256 + 256) →
      rb.x26 = addrWork + BitVec.ofNat 64 (k * 256) →
      rb.x27 = BitVec.ofNat 64 (k * 256) →
      iprop(Stage1Ctx rt data γs1 γr1 ∗
            regsOwnAt tid rb ∗ exclMonAt tid r ∗
            ghostHalf (Extra := Extra) γs1 k ∗
            ptsToBytes (addrData + BitVec.ofNat 64 (k * 256)) (.own (Iris.Qp.half 1)) (data.drop (k * 256)) ∗
            ptsToBytes (addrWork + BitVec.ofNat 64 (k * 256)) (.own 1) workRem ∗
            ptsToBytes (addrStack1Top - 96#64 - 64#64) (.own 1) scratch64 ∗
            Stage1SavedFrame s30 pad s28 s27 s26 s25 s24 s23 s22 s21 s20 s19 ∗
            (∀ rb' : MachineRegs, (regsOwnAt tid rb' ∗ erasedTrace) -∗ wpStop Program.pureMem stop tid ⊤ s30)) ⊢
        wpStop Program.pureMem stop tid ⊤ (addrStage1 + 0x3c#64) := by
  have hCtxCE : Stage1Ctx rt data γs1 γr1 ⊢
      iprop(codeWords (Extra := Extra) addrStage1 stage1Words ∗ erasedTrace) := by
    unfold Stage1Ctx
    mt_start as ⟨#hC, ⟨#u1, ⟨#u2, ⟨#u3, #hE⟩⟩⟩⟩
    mt_splitl []; · mt_exact hC
    mt_exact hE
  intro rem
  induction rem with
  | zero => intro k _ _ _ _ hrem hk; omega
  | succ rem' ih =>
    intro k workRem scratch64 rb r hrem hk hwork_len hscr_len hsp hx19 hx21 hx22 hx23 hx24 hx25 hx26 hx27
    let clen := (chunkAt data k).length
    have hclen_eq : clen = min 256 (data.length - k * 256) := chunkAt_length data k
    have hk_off : k * 256 < data.length := (lt_numChunks_iff data.length k).mp hk
    have hclen_le : clen ≤ data.length - k * 256 := by omega
    mt_start as ⟨#hCtx, ⟨hR, ⟨hEx, ⟨hGk, ⟨hData, ⟨hWork, ⟨hScr, ⟨hSaved, hK⟩⟩⟩⟩⟩⟩⟩⟩
    mt_apply (entails_cut_pipe hCtxCE); mt_splitl []; · mt_exact hCtx
    mt_intro ⟨#hCode, #hEr⟩
    -- Split `data.drop (k*256)` and `workRem` at `clen`
    have hsplitD : ptsToBytes (Extra := Extra) (addrData + BitVec.ofNat 64 (k * 256)) (.own (Iris.Qp.half 1)) (data.drop (k * 256)) ⊢
        iprop(ptsToBytes (addrData + BitVec.ofNat 64 (k * 256)) (.own (Iris.Qp.half 1)) (chunkAt data k) ∗
              ptsToBytes (addrData + BitVec.ofNat 64 (k * 256) + BitVec.ofNat 64 clen) (.own (Iris.Qp.half 1)) ((data.drop (k * 256)).drop clen)) := by
      rw [ptsToBytes_split_prefix _ _ _ clen (by simp; omega) (by simp; omega)]
      have htk : (data.drop (k * 256)).take clen = chunkAt data k := by
        unfold clen chunkAt
        rw [List.length_take, Nat.min_def]
        split
        · rfl
        · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      rw [htk]
    have hsplitW : ptsToBytes (Extra := Extra) (addrWork + BitVec.ofNat 64 (k * 256)) (.own 1) workRem ⊢
        iprop(ptsToBytes (addrWork + BitVec.ofNat 64 (k * 256)) (.own 1) (workRem.take clen) ∗
              ptsToBytes (addrWork + BitVec.ofNat 64 (k * 256) + BitVec.ofNat 64 clen) (.own 1) (workRem.drop clen)) := by
      rw [ptsToBytes_split_prefix _ _ _ clen (by omega) (by omega)]
    mt_apply (entails_cut_pipe hsplitD); mt_splitl [hData]; · mt_exact hData
    mt_intro ⟨hDataC, hDataT⟩
    mt_apply (entails_cut_pipe hsplitW); mt_splitl [hWork]; · mt_exact hWork
    mt_intro ⟨hWorkC, hWorkT⟩
    -- Stage 1: `+0x3c..+0x6c`
    mt_apply (stage1_loop_setup hdata_le hk hsp hx19 hx21 hx22 hx23 hx24 hx25 hx26 hx27)
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro %rbCp %hPCp hR
    obtain ⟨hc_sp, hc_8, hc_9, hc_10, hc_19, hc_20, hc_21, hc_22, hc_23, hc_24, hc_25, hc_26, hc_27, hc_28⟩ := hPCp
    -- Stage 2: `+0x6c..+0x9c`
    mt_apply (stage1_loop_body rt (workChunk := workRem.take clen) (γs1 := γs1) (γr1 := γr1) (r := r)
      hdata_le hk (by rw [List.length_take]; omega) hscr_len
      hc_sp hc_8 hc_9 hc_10 hc_19 hc_20 hc_21 hc_22 hc_23 hc_24 hc_25 hc_26 hc_27 hc_28)
    mt_splitl []; · mt_exact hCtx
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hGk]; · mt_exact hGk
    mt_splitl [hDataC]; · mt_exact hDataC
    mt_splitl [hWorkC]; · mt_exact hWorkC
    mt_splitl [hScr]; · mt_exact hScr
    mt_intro %rbS %scr' %hPS hR hEx hScr hGk1
    obtain ⟨hs_sp, hs_19, hs_21, hs_22, hs_23, hs_24, hs_25, hs_26, hs_28, hscr'⟩ := hPS
    -- Stage 3: `+0x9c..+0xb8`
    mt_apply (stage1_loop_advance hdata_le hk hs_sp hs_19 hs_21 hs_22 hs_23 hs_24 hs_25 hs_26 hs_28)
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro %rbNext %hPN hR
    obtain ⟨hn_sp, hn_19, hn_21, hn_22, hn_23, hn_24, hn_25, hn_26, hn_27⟩ := hPN
    by_cases hmore : (k + 1) * 256 < data.length
    · simp only [hmore, ↓reduceIte]
      have hcl256 : clen = 256 := by omega
      have hk1 : k + 1 < numChunks data.length := (lt_numChunks_iff data.length (k + 1)).mpr hmore
      have hdrop_eq : (data.drop (k * 256)).drop clen = data.drop ((k + 1) * 256) := by
        rw [List.drop_drop, hcl256, ← Nat.succ_mul]
      have hda_eq : addrData + BitVec.ofNat 64 (k * 256) + BitVec.ofNat 64 clen =
          addrData + BitVec.ofNat 64 ((k + 1) * 256) := by
        rw [hcl256]; exact bv_add_chunk256 addrData k
      have hwk_eq : addrWork + BitVec.ofNat 64 (k * 256) + BitVec.ofNat 64 clen =
          addrWork + BitVec.ofNat 64 ((k + 1) * 256) := by
        rw [hcl256]; exact bv_add_chunk256 addrWork k
      have hrem_next : rem' = numChunks data.length - (k + 1) := by
        rw [← Nat.sub_sub, ← hrem]; exact (Nat.add_sub_cancel rem' 1).symm
      have hwork_next : (workRem.drop clen).length = data.length - (k + 1) * 256 := by
        rw [List.length_drop, hwork_len, hcl256, Nat.sub_sub, ← Nat.succ_mul]
      mt_apply (ih (k + 1) (workRem.drop clen) scr' rbNext none hrem_next hk1 hwork_next hscr'
        hn_sp hn_19 hn_21 hn_22 hn_23 hn_24 hn_25 hn_26 hn_27)
      mt_splitl []; · mt_exact hCtx
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hEx]; · mt_exact hEx
      mt_splitl [hGk1]; · mt_exact hGk1
      mt_splitl [hDataT]; · rw [← hdrop_eq, ← hda_eq]; mt_exact hDataT
      mt_splitl [hWorkT]; · rw [← hwk_eq]; mt_exact hWorkT
      mt_splitl [hScr]; · mt_exact hScr
      mt_splitl [hSaved]; · mt_exact hSaved
      mt_exact hK
    · simp only [hmore, ↓reduceIte]
      have hk1_eq : k + 1 = numChunks data.length := nat_eq_numChunks_of_not_lt hk hmore
      mt_apply (stage1_epilogue rt (stop := stop) (tid := tid) (data := data) (γs1 := γs1) (γr1 := γr1)
        (rb := rbNext) (r := none)
        (s30 := s30) (pad := pad) (s28 := s28) (s27 := s27) (s26 := s26) (s25 := s25)
        (s24 := s24) (s23 := s23) (s22 := s22) (s21 := s21) (s20 := s20) (s19 := s19) hn_sp)
      mt_splitl []; · mt_exact hCtx
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hEx]; · mt_exact hEx
      mt_splitl [hGk1]; · rw [← hk1_eq]; mt_exact hGk1
      mt_splitl [hSaved]; · mt_exact hSaved
      mt_exact hK

/-- Post-prologue dispatch (`+0x1c..+0x3c`): empty-input branch to epilogue, or load `ctx`
    and initialize loop registers for `stage1_loop`. -/
private theorem stage1_after_prologue {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {data workBs scr64 : List (BitVec 8)} {γs1 γr1 : Iris.GName} {rbA : MachineRegs}
    {s30 pad s28 s27 s26 s25 s24 s23 s22 s21 s20 s19 : BitVec 64}
    (hdata_le : data.length ≤ 65536) (hwork_len : workBs.length = data.length)
    (hscr_len : scr64.length = 64)
    (hx0 : rbA.x0 = addrCtx) (hx21 : rbA.x21 = BitVec.ofNat 64 data.length)
    (hsp : rbA.sp = addrStack1Top - 96#64) :
    iprop(Stage1Ctx rt data γs1 γr1 ∗
          regsOwnAt tid rbA ∗ exclMonAt tid none ∗
          ghostHalf (Extra := Extra) γs1 0 ∗
          ptsTo64 addrCtx (.own 1) addrData ∗
          ptsTo64 (addrCtx + 8#64) (.own 1) addrWork ∗
          ptsToBytes addrData (.own (Iris.Qp.half 1)) data ∗
          ptsToBytes addrWork (.own 1) workBs ∗
          ptsToBytes (addrStack1Top - 160#64) (.own 1) scr64 ∗
          Stage1SavedFrame s30 pad s28 s27 s26 s25 s24 s23 s22 s21 s20 s19 ∗
          (∀ rb' : MachineRegs, (regsOwnAt tid rb' ∗ erasedTrace) -∗ wpStop Program.pureMem stop tid ⊤ s30)) ⊢
      wpStop Program.pureMem stop tid ⊤ (addrStage1 + 0x1c#64) := by
  have hCtxCE : Stage1Ctx rt data γs1 γr1 ⊢
      iprop(codeWords (Extra := Extra) addrStage1 stage1Words ∗ erasedTrace) := by
    unfold Stage1Ctx
    mt_start as ⟨#hC, ⟨#u1, ⟨#u2, ⟨#u3, #hE⟩⟩⟩⟩
    mt_splitl []; · mt_exact hC
    mt_exact hE
  mt_start as ⟨#hCtx, ⟨hR, ⟨hEx, ⟨hG0, ⟨hCtx0, ⟨hCtx8, ⟨hData, ⟨hWork, ⟨hScr, ⟨hSaved, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut_pipe hCtxCE); mt_splitl []; · mt_exact hCtx
  mt_intro ⟨#hCode, #hEr⟩
  -- +0x1c: cbz x21, +0xb8
  by_cases hzero : data.length = 0
  · have hnc0 : numChunks data.length = 0 := by unfold numChunks; omega
    mt_apply (wpStop_s1_pure (i := 7) (pc' := addrStage1 + 0xb8#64) (rb := rbA) (rb' := rbA)
      rfl rfl (s1_eval_cbz64 .x21 0x9c#64 (v := 0#64) true (by decide)
        (by reg_proj [hx21, hzero]) rfl rfl))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    mt_apply (stage1_epilogue rt (stop := stop) (tid := tid) (data := data) (γs1 := γs1) (γr1 := γr1)
      (rb := rbA) (r := none)
      (s30 := s30) (pad := pad) (s28 := s28) (s27 := s27) (s26 := s26) (s25 := s25)
      (s24 := s24) (s23 := s23) (s22 := s22) (s21 := s21) (s20 := s20) (s19 := s19) hsp)
    mt_splitl []; · mt_exact hCtx
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hG0]; · rw [hnc0]; mt_exact hG0
    mt_splitl [hSaved]; · mt_exact hSaved
    mt_exact hK
  · have hnz : (BitVec.ofNat 64 data.length == 0#64) = false := by
      apply beq_false_of_ne; intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : data.length < 2 ^ 64)] at this
      exact hzero this
    mt_apply (wpStop_s1_pure (i := 7) (pc' := addrStage1 + 0x20#64) (rb := rbA) (rb' := rbA)
      rfl rfl (s1_eval_cbz64 .x21 0x9c#64 (v := BitVec.ofNat 64 data.length) false (by decide)
        (by reg_proj [hx21]) hnz rfl))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- +0x20: ldp x24, x23, [x0]
    mt_apply (wpStop_s1_ldp64_off (i := 8) (pc' := addrStage1 + 0x24#64)
      (ea := addrCtx) (ea2 := addrCtx + 8#64) (off := 0#64)
      (v1 := addrData) (v2 := addrWork) (rn := .x0) (rt1 := .x24) (rt2 := .x23) (rb := rbA)
      rfl rfl rfl (by decide) (fun h => by cases h) (by reg_proj [hx0]; rfl) rfl)
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hCtx0]; · mt_exact hCtx0
    mt_splitl [hCtx8]; · mt_exact hCtx8
    mt_intro ⟨hR, _⟩
    -- +0x24: mov x22, xzr
    let r0 : MachineRegs := (rbA.writeReg64 .x24 addrData).writeReg64 .x23 addrWork
    let r1 : MachineRegs := r0.writeReg64 .x22 0#64
    mt_apply (wpStop_s1_pure (i := 9) (pc' := addrStage1 + 0x28#64) (rb := r0) (rb' := r1)
      rfl rfl (s1_eval_mov64 .xzr (by decide) rfl rfl))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- +0x28: mov x27, xzr
    let r2 : MachineRegs := r1.writeReg64 .x27 0#64
    mt_apply (wpStop_s1_pure (i := 10) (pc' := addrStage1 + 0x2c#64) (rb := r1) (rb' := r2)
      rfl rfl (s1_eval_mov64 .xzr (by decide) rfl rfl))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- +0x2c: mov w25, #0x100
    let r3 : MachineRegs := r2.writeReg64 .x25 256#64
    mt_apply (wpStop_s1_pure (i := 11) (pc' := addrStage1 + 0x30#64) (rb := r2) (rb' := r3)
      rfl rfl (s1_eval_movz32 0x100#16 0 (by decide) rfl rfl))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- +0x30..+0x34: nop; adr x19, g_ch1
    mt_apply (wpStop_s1_nop_adr (i := 12) (rd := .x19) (target := addrCh1)
      (pc' := addrStage1 + 0x38#64) (rb := r3) rfl rfl rfl rfl rfl (by decide) rfl rfl)
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- +0x38: mov x26, x23
    let r4 : MachineRegs := r3.writeReg64 .x19 addrCh1
    let rbL : MachineRegs := r4.writeReg64 .x26 addrWork
    mt_apply (wpStop_s1_pure (i := 14) (pc' := addrStage1 + 0x3c#64) (rb := r4) (rb' := rbL)
      rfl rfl (s1_eval_mov64 .x23 (by decide) rfl (by reg_proj [r4, r3, r2, r1, r0])))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    have h0_lt : 0 < numChunks data.length := (lt_numChunks_iff data.length 0).mpr (by omega)
    mt_apply (stage1_loop rt (stop := stop) (tid := tid) (data := data) (γs1 := γs1) (γr1 := γr1)
      (s30 := s30) (pad := pad) (s28 := s28) (s27 := s27) (s26 := s26) (s25 := s25)
      (s24 := s24) (s23 := s23) (s22 := s22) (s21 := s21) (s20 := s20) (s19 := s19)
      hdata_le (numChunks data.length) 0 workBs scr64 rbL none
      (by omega) h0_lt (by omega) hscr_len
      (by reg_proj [rbL, r4, r3, r2, r1, r0, hsp])
      (by reg_proj [rbL, r4])
      (by reg_proj [rbL, r4, r3, r2, r1, r0, hx21])
      (by reg_proj [rbL, r4, r3, r2, r1]; rfl)
      (by reg_proj [rbL, r4, r3, r2, r1, r0])
      (by reg_proj [rbL, r4, r3, r2, r1, r0]; simp)
      (by reg_proj [rbL, r4, r3])
      (by reg_proj [rbL]; simp)
      (by reg_proj [rbL, r4, r3, r2]))
    mt_splitl []; · mt_exact hCtx
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hG0]; · mt_exact hG0
    mt_splitl [hData]; · simp only [Nat.zero_mul, BitVec.add_zero, List.drop_zero]; mt_exact hData
    mt_splitl [hWork]; · simp only [Nat.zero_mul, BitVec.add_zero]; mt_exact hWork
    mt_splitl [hScr]; · rw [show addrStack1Top - 96#64 - 64#64 = addrStack1Top - 160#64 by decide]; mt_exact hScr
    mt_splitl [hSaved]; · mt_exact hSaved
    mt_exact hK

omit [InConstG Extra (GhostVarUR Nat)] in
/-- Carve `stage1_fn`'s 160-byte stack slice into 64B scratch + 12 callee-saved `ptsTo64` slots. -/
private theorem stage1_split160 (stkBs : List (BitVec 8)) (hstk_len : stkBs.length = 160) :
    ptsToBytes (Extra := Extra) (addrStack1Top - 160#64) (.own 1) stkBs ⊢
      iprop(ptsToBytes (addrStack1Top - 160#64) (.own 1) (stkBs.take 64) ∗
            ∃ f0 f8 f10 f18 f20 f28 f30 f38 f40 f48 f50 f58 : BitVec 64,
              Stage1SavedFrame f0 f8 f10 f18 f20 f28 f30 f38 f40 f48 f50 f58) := by
  rw [ptsToBytes_split_prefix _ _ stkBs 64 (by omega) (by omega),
      ptsToBytes_split_prefix _ _ (stkBs.drop 64) 16 (by simp; omega) (by simp; omega),
      ptsToBytes_split_prefix _ _ ((stkBs.drop 64).drop 16) 16 (by simp; omega) (by simp; omega),
      ptsToBytes_split_prefix _ _ (((stkBs.drop 64).drop 16).drop 16) 16 (by simp; omega) (by simp; omega),
      ptsToBytes_split_prefix _ _ ((((stkBs.drop 64).drop 16).drop 16).drop 16) 16 (by simp; omega) (by simp; omega),
      ptsToBytes_split_prefix _ _ (((((stkBs.drop 64).drop 16).drop 16).drop 16).drop 16) 16 (by simp; omega) (by simp; omega)]
  simp only [List.drop_drop,
    show addrStack1Top - 160#64 + 64#64 = addrStack1Top - 96#64 by decide,
    show addrStack1Top - 96#64 + 16#64 + 16#64 = addrStack1Top - 96#64 + 32#64 by decide,
    show addrStack1Top - 96#64 + 32#64 + 16#64 = addrStack1Top - 96#64 + 48#64 by decide,
    show addrStack1Top - 96#64 + 48#64 + 16#64 = addrStack1Top - 96#64 + 64#64 by decide,
    show addrStack1Top - 96#64 + 64#64 + 16#64 = addrStack1Top - 96#64 + 80#64 by decide]
  mt_start as ⟨hScr, ⟨hA, ⟨hB, ⟨hC, ⟨hD, ⟨hE, hF⟩⟩⟩⟩⟩⟩
  mt_splitl [hScr]; · mt_exact hScr
  mt_apply (entails_cut_pipe (ptsToBytes_split_16 (Extra := Extra) (addrStack1Top - 96#64) (.own 1) ((stkBs.drop 64).take 16) (by simp; omega))); mt_splitl [hA]; · mt_exact hA
  mt_intro ⟨%f0, ⟨%f8, ⟨hf0, hf8⟩⟩⟩
  mt_apply (entails_cut_pipe (ptsToBytes_split_16 (Extra := Extra) (addrStack1Top - 96#64 + 16#64) (.own 1) ((stkBs.drop 80).take 16) (by simp; omega))); mt_splitl [hB]; · mt_exact hB
  mt_intro ⟨%f10, ⟨%f18, ⟨hf10, hf18⟩⟩⟩
  mt_apply (entails_cut_pipe (ptsToBytes_split_16 (Extra := Extra) (addrStack1Top - 96#64 + 32#64) (.own 1) ((stkBs.drop 96).take 16) (by simp; omega))); mt_splitl [hC]; · mt_exact hC
  mt_intro ⟨%f20, ⟨%f28, ⟨hf20, hf28⟩⟩⟩
  mt_apply (entails_cut_pipe (ptsToBytes_split_16 (Extra := Extra) (addrStack1Top - 96#64 + 48#64) (.own 1) ((stkBs.drop 112).take 16) (by simp; omega))); mt_splitl [hD]; · mt_exact hD
  mt_intro ⟨%f30, ⟨%f38, ⟨hf30, hf38⟩⟩⟩
  mt_apply (entails_cut_pipe (ptsToBytes_split_16 (Extra := Extra) (addrStack1Top - 96#64 + 64#64) (.own 1) ((stkBs.drop 128).take 16) (by simp; omega))); mt_splitl [hE]; · mt_exact hE
  mt_intro ⟨%f40, ⟨%f48, ⟨hf40, hf48⟩⟩⟩
  mt_apply (entails_cut_pipe (ptsToBytes_split_16 (Extra := Extra) (addrStack1Top - 96#64 + 80#64) (.own 1) (stkBs.drop 144) (by simp; omega))); mt_splitl [hF]; · mt_exact hF
  mt_intro ⟨%f50, ⟨%f58, ⟨hf50, hf58⟩⟩⟩
  mt_exists f0, f8, f10, f18, f20, f28, f30, f38, f40, f48, f50, f58
  unfold Stage1SavedFrame
  rw [add_off_eq _ 16#64 8#64 24#64 rfl, add_off_eq _ 32#64 8#64 40#64 rfl,
      add_off_eq _ 48#64 8#64 56#64 rfl, add_off_eq _ 64#64 8#64 72#64 rfl,
      add_off_eq _ 80#64 8#64 88#64 rfl]
  mt_splitl [hf0]; · mt_exact hf0
  mt_splitl [hf8]; · mt_exact hf8
  mt_splitl [hf10]; · mt_exact hf10
  mt_splitl [hf18]; · mt_exact hf18
  mt_splitl [hf20]; · mt_exact hf20
  mt_splitl [hf28]; · mt_exact hf28
  mt_splitl [hf30]; · mt_exact hf30
  mt_splitl [hf38]; · mt_exact hf38
  mt_splitl [hf40]; · mt_exact hf40
  mt_splitl [hf48]; · mt_exact hf48
  mt_splitl [hf50]; · mt_exact hf50
  mt_exact hf58

/-- Prologue (`+0x00..+0x1c`): save `x30`, `x22..x21`, load `ctx->len` into `x21`, save
    `x28..x23, x20..x19`, pack `Stage1SavedFrame`, and enter `stage1_after_prologue`. -/
private theorem stage1_prologue {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {data workBs stkBs : List (BitVec 8)} {γs1 γr1 : Iris.GName} {rb : MachineRegs}
    (hdata_le : data.length ≤ 65536) (hwork_len : workBs.length = data.length)
    (hstk_len : stkBs.length = 160)
    (hx0 : rb.x0 = addrCtx) (hsp : rb.sp = addrStack1Top) :
    iprop(Stage1Ctx rt data γs1 γr1 ∗
          regsOwnAt tid rb ∗ exclMonAt tid none ∗
          ghostHalf (Extra := Extra) γs1 0 ∗
          ptsTo64 addrCtx (.own 1) addrData ∗
          ptsTo64 (addrCtx + 8#64) (.own 1) addrWork ∗
          ptsTo64 (addrCtx + 16#64) (.own 1) (BitVec.ofNat 64 data.length) ∗
          ptsToBytes addrData (.own (Iris.Qp.half 1)) data ∗
          ptsToBytes addrWork (.own 1) workBs ∗
          ptsToBytes (addrStack1Top - 160#64) (.own 1) stkBs ∗
          (∀ rb' : MachineRegs, (regsOwnAt tid rb' ∗ erasedTrace) -∗ wpStop Program.pureMem stop tid ⊤ rb.x30)) ⊢
      wpStop Program.pureMem stop tid ⊤ addrStage1 := by
  have hCtxCE : Stage1Ctx rt data γs1 γr1 ⊢
      iprop(codeWords (Extra := Extra) addrStage1 stage1Words ∗ erasedTrace) := by
    unfold Stage1Ctx
    mt_start as ⟨#hC, ⟨#u1, ⟨#u2, ⟨#u3, #hE⟩⟩⟩⟩
    mt_splitl []; · mt_exact hC
    mt_exact hE
  mt_start as ⟨#hCtx, ⟨hR, ⟨hEx, ⟨hG0, ⟨hCtx0, ⟨hCtx8, ⟨hCtx10, ⟨hData, ⟨hWork, ⟨hStk, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut_pipe hCtxCE); mt_splitl []; · mt_exact hCtx
  mt_intro ⟨#hCode, #hEr⟩
  mt_apply (entails_cut_pipe (stage1_split160 (Extra := Extra) stkBs hstk_len))
  mt_splitl [hStk]; · mt_exact hStk
  mt_intro ⟨hScr, ⟨%f0, ⟨%f8, ⟨%f10, ⟨%f18, ⟨%f20, ⟨%f28, ⟨%f30, ⟨%f38, ⟨%f40, ⟨%f48, ⟨%f50, ⟨%f58, hFr⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut_pipe (P := Stage1SavedFrame (Extra := Extra) f0 f8 f10 f18 f20 f28 f30 f38 f40 f48 f50 f58)
    (Q := iprop(ptsTo64 (addrStack1Top - 96#64) (.own 1) f0 ∗
                ptsTo64 (addrStack1Top - 96#64 + 8#64) (.own 1) f8 ∗
                ptsTo64 (addrStack1Top - 96#64 + 16#64) (.own 1) f10 ∗
                ptsTo64 (addrStack1Top - 96#64 + 24#64) (.own 1) f18 ∗
                ptsTo64 (addrStack1Top - 96#64 + 32#64) (.own 1) f20 ∗
                ptsTo64 (addrStack1Top - 96#64 + 40#64) (.own 1) f28 ∗
                ptsTo64 (addrStack1Top - 96#64 + 48#64) (.own 1) f30 ∗
                ptsTo64 (addrStack1Top - 96#64 + 56#64) (.own 1) f38 ∗
                ptsTo64 (addrStack1Top - 96#64 + 64#64) (.own 1) f40 ∗
                ptsTo64 (addrStack1Top - 96#64 + 72#64) (.own 1) f48 ∗
                ptsTo64 (addrStack1Top - 96#64 + 80#64) (.own 1) f50 ∗
                ptsTo64 (addrStack1Top - 96#64 + 88#64) (.own 1) f58))
    (by unfold Stage1SavedFrame; exact .rfl))
  mt_splitl [hFr]; · mt_exact hFr
  mt_intro ⟨hF0, ⟨hF8, ⟨hF10, ⟨hF18, ⟨hF20, ⟨hF28, ⟨hF30, ⟨hF38, ⟨hF40, ⟨hF48, ⟨hF50, hF58⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- +0x00: str x30, [sp, #-0x60]!
  mt_apply (wpStop_s1_str64_preIdx (i := 0) (pc' := addrStage1 + 4#64)
    (ea := addrStack1Top - 96#64) (off := (-96#64)) (old := f0) (val := rb.x30)
    (rt := .x30) (rb := rb) (r := none)
    rfl (by simp) rfl (by decide) (by rw [hsp]; exact stage1_top_mod16)
    (by rw [hsp]; decide) rfl)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hF0]; · mt_exact hF0
  mt_intro ⟨hR, ⟨hEx, hF0⟩⟩
  -- +0x04: stp x22, x21, [sp, #0x40]
  let rb1 : MachineRegs := rb.writeReg64 .sp (addrStack1Top - 96#64)
  have hsp1 : rb1.sp = addrStack1Top - 96#64 := by reg_proj [rb1]
  mt_apply (wpStop_s1_stp64_sp (i := 1) (pc' := addrStage1 + 8#64)
    (ea := addrStack1Top - 96#64 + 64#64) (ea2 := addrStack1Top - 96#64 + 72#64)
    (off := 64#64) (old1 := f40) (old2 := f48) (val1 := rb.x22) (val2 := rb.x21)
    (rt1 := .x22) (rt2 := .x21) (rb := rb1) (r := none)
    rfl rfl rfl (by decide) (by rw [hsp1]; exact stage1_sp_mod16)
    (by rw [hsp1]) (add_off_eq _ _ _ _ rfl) (by reg_proj [rb1]) (by reg_proj [rb1]))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hF40]; · mt_exact hF40
  mt_splitl [hF48]; · mt_exact hF48
  mt_intro ⟨hR, ⟨hEx, ⟨hF40, hF48⟩⟩⟩
  -- +0x08: ldr x21, [x0, #0x10]
  mt_apply (wpStop_s1_ldr64_off (i := 2) (pc' := addrStage1 + 0xc#64)
    (ea := addrCtx + 16#64) (off := 16#64) (v := BitVec.ofNat 64 data.length)
    (rn := .x0) (rt := .x21) (rb := rb1)
    rfl rfl rfl (by decide) (fun h => by cases h) (by reg_proj [rb1, hx0]))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hCtx10]; · mt_exact hCtx10
  mt_intro ⟨hR, _⟩
  -- +0x0c..+0x18: save x28..x23, x20..x19
  let rbA : MachineRegs := rb1.writeReg64 .x21 (BitVec.ofNat 64 data.length)
  have hspA : rbA.sp = addrStack1Top - 96#64 := by reg_proj [rbA, hsp1]
  have hspA16 : rbA.sp.toNat % 16 = 0 := by rw [hspA]; exact stage1_sp_mod16
  mt_apply (wpStop_s1_stp64_sp (i := 3) (pc' := addrStage1 + 0x10#64)
    (ea := addrStack1Top - 96#64 + 16#64) (ea2 := addrStack1Top - 96#64 + 24#64)
    (off := 16#64) (old1 := f10) (old2 := f18) (val1 := rb.x28) (val2 := rb.x27)
    (rt1 := .x28) (rt2 := .x27) (rb := rbA) (r := none)
    rfl rfl rfl (by decide) hspA16 (by rw [hspA]) (add_off_eq _ _ _ _ rfl)
    (by reg_proj [rbA, rb1]) (by reg_proj [rbA, rb1]))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hF10]; · mt_exact hF10
  mt_splitl [hF18]; · mt_exact hF18
  mt_intro ⟨hR, ⟨hEx, ⟨hF10, hF18⟩⟩⟩
  mt_apply (wpStop_s1_stp64_sp (i := 4) (pc' := addrStage1 + 0x14#64)
    (ea := addrStack1Top - 96#64 + 32#64) (ea2 := addrStack1Top - 96#64 + 40#64)
    (off := 32#64) (old1 := f20) (old2 := f28) (val1 := rb.x26) (val2 := rb.x25)
    (rt1 := .x26) (rt2 := .x25) (rb := rbA) (r := none)
    rfl rfl rfl (by decide) hspA16 (by rw [hspA]) (add_off_eq _ _ _ _ rfl)
    (by reg_proj [rbA, rb1]) (by reg_proj [rbA, rb1]))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hF20]; · mt_exact hF20
  mt_splitl [hF28]; · mt_exact hF28
  mt_intro ⟨hR, ⟨hEx, ⟨hF20, hF28⟩⟩⟩
  mt_apply (wpStop_s1_stp64_sp (i := 5) (pc' := addrStage1 + 0x18#64)
    (ea := addrStack1Top - 96#64 + 48#64) (ea2 := addrStack1Top - 96#64 + 56#64)
    (off := 48#64) (old1 := f30) (old2 := f38) (val1 := rb.x24) (val2 := rb.x23)
    (rt1 := .x24) (rt2 := .x23) (rb := rbA) (r := none)
    rfl rfl rfl (by decide) hspA16 (by rw [hspA]) (add_off_eq _ _ _ _ rfl)
    (by reg_proj [rbA, rb1]) (by reg_proj [rbA, rb1]))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hF30]; · mt_exact hF30
  mt_splitl [hF38]; · mt_exact hF38
  mt_intro ⟨hR, ⟨hEx, ⟨hF30, hF38⟩⟩⟩
  mt_apply (wpStop_s1_stp64_sp (i := 6) (pc' := addrStage1 + 0x1c#64)
    (ea := addrStack1Top - 96#64 + 80#64) (ea2 := addrStack1Top - 96#64 + 88#64)
    (off := 80#64) (old1 := f50) (old2 := f58) (val1 := rb.x20) (val2 := rb.x19)
    (rt1 := .x20) (rt2 := .x19) (rb := rbA) (r := none)
    rfl rfl rfl (by decide) hspA16 (by rw [hspA]) (add_off_eq _ _ _ _ rfl)
    (by reg_proj [rbA, rb1]) (by reg_proj [rbA, rb1]))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hF50]; · mt_exact hF50
  mt_splitl [hF58]; · mt_exact hF58
  mt_intro ⟨hR, ⟨hEx, ⟨hF50, hF58⟩⟩⟩
  -- Pack `Stage1SavedFrame` and continue at `+0x1c`
  mt_apply (stage1_after_prologue rt (stop := stop) (tid := tid) (data := data) (workBs := workBs)
    (scr64 := stkBs.take 64) (γs1 := γs1) (γr1 := γr1) (rbA := rbA)
    (s30 := rb.x30) (pad := f8) (s28 := rb.x28) (s27 := rb.x27) (s26 := rb.x26) (s25 := rb.x25)
    (s24 := rb.x24) (s23 := rb.x23) (s22 := rb.x22) (s21 := rb.x21) (s20 := rb.x20) (s19 := rb.x19)
    hdata_le hwork_len (by rw [List.length_take, hstk_len]; decide)
    (by reg_proj [rbA, rb1, hx0]) (by reg_proj [rbA]) hspA)
  mt_splitl []; · mt_exact hCtx
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hG0]; · mt_exact hG0
  mt_splitl [hCtx0]; · mt_exact hCtx0
  mt_splitl [hCtx8]; · mt_exact hCtx8
  mt_splitl [hData]; · mt_exact hData
  mt_splitl [hWork]; · mt_exact hWork
  mt_splitl [hScr]; · mt_exact hScr
  mt_splitl [hF0, hF8, hF10, hF18, hF20, hF28, hF30, hF38, hF40, hF48, hF50, hF58]
  · unfold Stage1SavedFrame
    mt_splitl [hF0]; · mt_exact hF0
    mt_splitl [hF8]; · mt_exact hF8
    mt_splitl [hF10]; · mt_exact hF10
    mt_splitl [hF18]; · mt_exact hF18
    mt_splitl [hF20]; · mt_exact hF20
    mt_splitl [hF28]; · mt_exact hF28
    mt_splitl [hF30]; · mt_exact hF30
    mt_splitl [hF38]; · mt_exact hF38
    mt_splitl [hF40]; · mt_exact hF40
    mt_splitl [hF48]; · mt_exact hF48
    mt_splitl [hF50]; · mt_exact hF50
    mt_exact hF58
  mt_exact hK

/-- End-to-end `MtWpUnified` specification for worker thread 1 (`stage1_fn`), parametric over `rt`. -/
public theorem stage1_fn_spec {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {data workBs stkBs : List (BitVec 8)} {γs1 γr1 : Iris.GName} {rb : MachineRegs}
    (hdata_le : data.length ≤ 65536) (hwork_len : workBs.length = data.length)
    (hstk_len : stkBs.length = 160)
    (hx0 : rb.x0 = addrCtx) (hsp : rb.sp = addrStack1Top) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt addrStage1 ((pipelineReverseBytes.drop 0x50c).take 220))) ∗
          rt.RuntimeCode ∗
          codeWords (Extra := Extra) addrRevBytes reverseBytesWords ∗
          rt.Chan nCh1Mu nCh1Seq addrCh1 addrCh1Buf 4 (pipeUserGhost (Extra := Extra) addrWork data true γs1 γr1) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗
          ghostHalf (Extra := Extra) γs1 0 ∗
          ptsTo64 addrCtx (.own 1) addrData ∗
          ptsTo64 (addrCtx + 8#64) (.own 1) addrWork ∗
          ptsTo64 (addrCtx + 16#64) (.own 1) (BitVec.ofNat 64 data.length) ∗
          ptsToBytes addrData (.own (Iris.Qp.half 1)) data ∗
          ptsToBytes addrWork (.own 1) workBs ∗
          ptsToBytes (addrStack1Top - 160#64) (.own 1) stkBs ∗
          (∀ rb' : MachineRegs, (regsOwnAt tid rb' ∗ erasedTrace) -∗ wpStop Program.pureMem stop tid ⊤ rb.x30)) ⊢
      wpStop Program.pureMem stop tid ⊤ addrStage1 := by
  mt_start as ⟨#hAtom, ⟨#hRt, ⟨#hRev, ⟨#hCh1, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hG0, ⟨hCtx0, ⟨hCtx8, ⟨hCtx10, ⟨hData, ⟨hWork, ⟨hStk, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut_pipe (stage1_frag_to_codeWords (Extra := Extra)))
  mt_splitl []; · mt_exact hAtom
  mt_intro #hCode
  mt_apply (stage1_prologue rt (γs1 := γs1) (γr1 := γr1) hdata_le hwork_len hstk_len hx0 hsp)
  mt_splitl []
  · unfold Stage1Ctx
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hRt
    mt_splitl []; · mt_exact hRev
    mt_splitl []; · mt_exact hCh1
    mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hG0]; · mt_exact hG0
  mt_splitl [hCtx0]; · mt_exact hCtx0
  mt_splitl [hCtx8]; · mt_exact hCtx8
  mt_splitl [hCtx10]; · mt_exact hCtx10
  mt_splitl [hData]; · mt_exact hData
  mt_splitl [hWork]; · mt_exact hWork
  mt_splitl [hStk]; · mt_exact hStk
  mt_exact hK

end Stage1

end CaseStudies.MiniThreadRT.Proofs.Programs.PipelineReverse
