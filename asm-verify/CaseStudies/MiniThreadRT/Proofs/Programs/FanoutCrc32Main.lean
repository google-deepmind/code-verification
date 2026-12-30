/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Spec.Top
public import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
public import CaseStudies.MiniThreadRT.Proofs.Programs.FanoutCrc32Worker

import CaseStudies.MiniThreadRT.Proofs.Pure.Models
import CaseStudies.MiniThreadRT.Proofs.Programs.FanoutCrc32Steps
import CaseStudies.MiniThreadRT.Proofs.Programs.FanoutCrc32Ghost
import CaseStudies.MiniThreadRT.Proofs.Programs.RegProj
import CaseStudies.MiniThreadRT.Generated.FanoutCrc32Placement
import ProofLib.Arm64.BV.Decode
import ProofLib.Arm64.Concurrent.Lib.ElfBridge
import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Arm64.Concurrent.Lib.SeqLift
import ProofLib.Core.Process.FastElfCore
import Iris.BI.DerivedLaws
import Iris.BI.Instances

/-!
# Parametric `c_main` Proof for `fanout_crc32` (137 insns at `0x10105f4`)

Proves `c_main_spec` parametrically over an abstract `rt : MiniThreadRTIface FanoutExtra fanoutAddrs`
without importing `Proofs.Runtime.Impl` or any runtime implementation module.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.FanoutCrc32

open Arm64 Arm64.Process
open AtomSep (MachineRegs evalPureInstr? fragCodeAt fragStdin fragSigAltStack fragSigMask)
open AtomSep.ObjLink
open CaseStudies.MiniThreadRT.Proofs.Programs.RegProj
open AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT
open CaseStudies.MiniThreadRT.FanoutCrc32
open CaseStudies.MiniThreadRT.Proofs.Pure
open CaseStudies.MiniThreadRT.Proofs.Runtime
open Iris Iris.BI

/-! ## 1. Sealed `c_main` Code Fragment, Hoisted `codeWords`, & Context Bundles -/

private def mainWords : List (BitVec 32) :=
  [ 0xd10183ff#32, 0xd503201f#32, 0x100813c0#32, 0x52a00021#32,
    0xa90267fe#32, 0xa9035ff8#32, 0xa90457f6#32, 0xa9054ff4#32,
    0x97ffff02#32, 0xaa0003f3#32, 0xd503201f#32, 0x10081000#32,
    0xd503201f#32, 0x10101281#32, 0x52800802#32, 0x97ffff3e#32,
    0xd503201f#32, 0x10081080#32, 0xd503201f#32, 0x101041c1#32,
    0x52800802#32, 0x97ffff38#32, 0xd503201f#32, 0x10081114#32,
    0xaa1403e0#32, 0x97ffff1c#32, 0xf0000115#32, 0x911202b5#32,
    0x52800097#32, 0xd503201f#32, 0x10fff876#32, 0xaa1403e0#32,
    0x52800021#32, 0x97ffff16#32, 0xaa1603e0#32, 0xaa1f03e1#32,
    0xaa1503e2#32, 0x97ffffaa#32, 0xf10006f7#32, 0x91400ab5#32,
    0x54fffee1#32, 0x910ffe68#32, 0xd34afd17#32, 0xb40002b7#32,
    0xaa1f03f8#32, 0xaa1f03f4#32, 0x52808019#32, 0xd503201f#32,
    0x10080e15#32, 0xd503201f#32, 0x10080b36#32, 0xeb19027f#32,
    0xaa1603e0#32, 0xaa1403e1#32, 0x9a993268#32, 0xaa1503e2#32,
    0x8b180103#32, 0x97ffff19#32, 0x91000694#32, 0x91100339#32,
    0xd1100318#32, 0xeb1402ff#32, 0x911002b5#32, 0x54fffe81#32,
    0xd503201f#32, 0x10080940#32, 0x97ffff7b#32, 0xd503201f#32,
    0x10080b60#32, 0x97fffefd#32, 0xd503201f#32, 0x100809d4#32,
    0xaa1403e0#32, 0x97ffff74#32, 0x910023e1#32, 0xaa1403e0#32,
    0x97ffff3b#32, 0xaa1f03f5#32, 0x340002a0#32, 0xd503201f#32,
    0x10146a76#32, 0xd503201f#32, 0x10146c38#32, 0x52800039#32,
    0xd503201f#32, 0x10080814#32, 0xf94007e8#32, 0xeb17011f#32,
    0x54000502#32, 0x38686ac9#32, 0x350004c9#32, 0xf9400be9#32,
    0x910023e1#32, 0xaa1403e0#32, 0x38286ad9#32, 0x910006b5#32,
    0xb8287b09#32, 0x97ffff26#32, 0x35fffe80#32, 0xeb1702bf#32,
    0x54000441#32, 0xb40002b7#32, 0xaa1f03f5#32, 0xd503201f#32,
    0x10080714#32, 0xd503201f#32, 0x10146936#32, 0x52808018#32,
    0xeb18027f#32, 0xb84046d9#32, 0x9a983268#32, 0x2a1f03e0#32,
    0xaa1403e1#32, 0x8b150102#32, 0x97fffeab#32, 0x6b00033f#32,
    0x540001e1#32, 0xd10006f7#32, 0x91100318#32, 0xd11002b5#32,
    0x91100294#32, 0xb5fffe77#32, 0xa9454ff4#32, 0xa94457f6#32,
    0xa9435ff8#32, 0xa94267fe#32, 0x910183ff#32, 0xd65f03c0#32,
    0xd503201f#32, 0x10f7cd20#32, 0x97fffe73#32, 0x90ffff80#32,
    0x9105f000#32, 0x97fffe70#32, 0x90ffff80#32, 0x91056000#32,
    0x97fffe6d#32 ]

private theorem main_slice_eq_words :
    fanoutCrc32CMainSlice = wordsToBytes mainWords := by
  have h : (fanoutCrc32CMainSlice == wordsToBytes mainWords) = true := by exact_refl_true
  exact eq_of_beq h

private theorem c_main_slice_check :
    FastElfCore.checkSortedSubslices fanoutCrc32Bytes [(0x5f4, fanoutCrc32CMainSlice)] = true := by
  exact_refl_true

/-- Sealed persistent fragment for `c_main`'s linked machine code at `0x10105f4`. -/
public noncomputable def mainCode : MtIPropFor FanoutExtra :=
  ownMtFrag (Extra := FanoutExtra) (atTid mainTid (fragCodeAt 0x10105f4#64 fanoutCrc32CMainSlice))

public instance instPersistentMainCode : Persistent mainCode := by
  unfold mainCode; infer_instance

private theorem mainWords_len : mainWords.length = 137 := rfl

public theorem mainCode_of_slice {sl : List (BitVec 8)}
    (hsl : sl = (fanoutCrc32Bytes.drop 0x5f4).take 548) :
    ownMtFrag (Extra := FanoutExtra) (atTid mainTid (fragCodeAt 0x10105f4#64 sl)) ⊢ mainCode := by
  have hmem : (0x5f4, fanoutCrc32CMainSlice) ∈ [(0x5f4, fanoutCrc32CMainSlice)] := by simp
  have hcm := (FastElfCore.checkSortedSubslices_mem_sound c_main_slice_check hmem).2
  have hlen : fanoutCrc32CMainSlice.length = 548 := by
    rw [main_slice_eq_words, wordsToBytes_length, mainWords_len]
  rw [hlen] at hcm
  rw [hsl, hcm]
  unfold mainCode; exact .rfl

private theorem mainCode_to_codeWords :
    mainCode ⊢ codeWords (Extra := FanoutExtra) 0x10105f4#64 mainWords := by
  unfold mainCode
  rw [main_slice_eq_words]
  exact codeWords_of_frag 0x10105f4#64 mainWords (by rw [mainWords_len]; omega)

private noncomputable def MainCtx (rt : MiniThreadRTIface FanoutExtra fanoutAddrs)
    (γ : FanoutHandle) (γWg : rt.WgHandle)
    (dataBytes : List (BitVec 8)) (len nchunks : Nat) : MtIPropFor FanoutExtra :=
  iprop(codeWords (Extra := FanoutExtra) 0x10105f4#64 mainWords ∗
        FanoutCtx rt γ γWg dataBytes len nchunks)

private instance instPersistentMainCtx (rt : MiniThreadRTIface FanoutExtra fanoutAddrs)
    (γ : FanoutHandle) (γWg : rt.WgHandle)
    (dataBytes : List (BitVec 8)) (len nchunks : Nat) :
    Persistent (MainCtx rt γ γWg dataBytes len nchunks) := by
  unfold MainCtx; infer_instance

/-- Opaque bundle of `c_main`'s 8 callee-saved stack slots `[sp1+0x20..sp1+0x60)`. -/
private noncomputable def SavedRegs (sp1 retPc v25 v24 v23 v22 v21 v20 v19 : BitVec 64) :
    MtIPropFor FanoutExtra :=
  iprop(ptsTo64 (sp1 + 0x20#64) (.own 1) retPc ∗
        ptsTo64 (sp1 + 0x28#64) (.own 1) v25 ∗
        ptsTo64 (sp1 + 0x30#64) (.own 1) v24 ∗
        ptsTo64 (sp1 + 0x38#64) (.own 1) v23 ∗
        ptsTo64 (sp1 + 0x40#64) (.own 1) v22 ∗
        ptsTo64 (sp1 + 0x48#64) (.own 1) v21 ∗
        ptsTo64 (sp1 + 0x50#64) (.own 1) v20 ∗
        ptsTo64 (sp1 + 0x58#64) (.own 1) v19)

/-! ## 2. Direct O(1) `codeWords` Stepping Lemmas & Pure Evaluators -/

private theorem mainBase_add_mul4_mod4 (i : Nat) :
    (0x10105f4#64 + BitVec.ofNat 64 (4 * i)).toNat % 4 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  change (0x10105f4 + 4 * i % 2 ^ 64) % 2 ^ 64 % 4 = 0
  omega

private theorem add_off_eq (sp1 a b c : BitVec 64) (h : a + b = c) : sp1 + a + b = sp1 + c := by
  rw [BitVec.add_assoc, h]

private theorem bv_add_chunk1024 (base : BitVec 64) (i : Nat) :
    (base + BitVec.ofNat 64 (i * 1024)) + BitVec.ofNat 64 1024 =
      base + BitVec.ofNat 64 ((i + 1) * 1024) := by
  rw [BitVec.add_assoc]
  exact congrArg (base + ·) (by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.succ_mul])

private theorem evalPure_nop (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd503201f#32 rb = some (pc + 4#64, rb) := by
  have hd : Arm64.decode 0xd503201f#32 = some .nop := by decide
  exact evalPureWord?_of_dec hd rfl (AtomSep.evalPureInstr?_nop pc rb)

private theorem wpStop_m_pure {stop : MtState → List Arm64.Effect → Prop}
    {i : Nat} {w : BitVec 32} {pc pc' : BitVec 64} {rb rb' : MachineRegs}
    (hget : mainWords[i]? = some w)
    (hpc : pc = 0x10105f4#64 + BitVec.ofNat 64 (4 * i))
    (heval : evalPureWord? pc w rb = some (pc', rb')) :
    iprop(codeWords (Extra := FanoutExtra) 0x10105f4#64 mainWords ∗ erasedTrace ∗
          regsOwnAt mainTid rb ∗ (regsOwnAt mainTid rb' -∗ wpStop Program.pureMem stop mainTid ⊤ pc')) ⊢
      wpStop Program.pureMem stop mainTid ⊤ pc := by
  have hcw := codeWords_lookup (Extra := FanoutExtra) (pc := 0x10105f4#64) (addr := pc) i hget hpc
  have hal : pc.toNat % 4 = 0 := by rw [hpc]; exact mainBase_add_mul4_mod4 i
  exact (BI.sep_mono hcw .rfl).trans (wpStop_pure_step hal heval)

private theorem wpStop_m_pure_lc {stop : MtState → List Arm64.Effect → Prop}
    {i : Nat} {w : BitVec 32} {pc pc' : BitVec 64} {rb rb' : MachineRegs}
    (hget : mainWords[i]? = some w)
    (hpc : pc = 0x10105f4#64 + BitVec.ofNat 64 (4 * i))
    (heval : evalPureWord? pc w rb = some (pc', rb')) :
    iprop(codeWords (Extra := FanoutExtra) 0x10105f4#64 mainWords ∗ erasedTrace ∗
          regsOwnAt mainTid rb ∗
          ((£ 1 : MtIPropFor FanoutExtra) -∗ regsOwnAt mainTid rb' -∗
            wpStop Program.pureMem stop mainTid ⊤ pc')) ⊢
      wpStop Program.pureMem stop mainTid ⊤ pc := by
  have hcw := codeWords_lookup (Extra := FanoutExtra) (pc := 0x10105f4#64) (addr := pc) i hget hpc
  have hal : pc.toNat % 4 = 0 := by rw [hpc]; exact mainBase_add_mul4_mod4 i
  exact (BI.sep_mono hcw .rfl).trans (wpStop_pure_step_lc hal heval)

private theorem wpStop_m_pure_later {stop : MtState → List Arm64.Effect → Prop}
    {i : Nat} {w : BitVec 32} {pc pc' : BitVec 64} {rb rb' : MachineRegs}
    (hget : mainWords[i]? = some w)
    (hpc : pc = 0x10105f4#64 + BitVec.ofNat 64 (4 * i))
    (heval : evalPureWord? pc w rb = some (pc', rb')) :
    iprop(codeWords (Extra := FanoutExtra) 0x10105f4#64 mainWords ∗ erasedTrace ∗
          regsOwnAt mainTid rb ∗
          BIBase.later iprop((£ 1 : MtIPropFor FanoutExtra) -∗ regsOwnAt mainTid rb' -∗
            wpStop Program.pureMem stop mainTid ⊤ pc')) ⊢
      wpStop Program.pureMem stop mainTid ⊤ pc := by
  have hcw := codeWords_lookup (Extra := FanoutExtra) (pc := 0x10105f4#64) (addr := pc) i hget hpc
  have hal : pc.toNat % 4 = 0 := by rw [hpc]; exact mainBase_add_mul4_mod4 i
  have hstep := wpOneStep_evalPureWord (Extra := FanoutExtra) (prog := Program.pureMem)
    (stop := stop) (W := wpStop Program.pureMem stop) (tid := mainTid) (E := ⊤) hal heval
  have h1 : iprop((codeWord (Extra := FanoutExtra) pc w ∗ regsOwnAt mainTid rb ∗ erasedTrace) ∗
      BIBase.later iprop((£ 1 : MtIPropFor FanoutExtra) -∗ regsOwnAt mainTid rb' -∗
        wpStop Program.pureMem stop mainTid ⊤ pc')) ⊢
      wpStop Program.pureMem stop mainTid ⊤ pc := by
    refine wpStop_step_run_later hstep (L := iprop((£ 1 : MtIPropFor FanoutExtra) -∗ regsOwnAt mainTid rb' -∗
        wpStop Program.pureMem stop mainTid ⊤ pc')) (R := iprop(emp))
      (by mt_start as ⟨hA, hL⟩; mt_splitl [hA]; · mt_exact hA
          mt_splitl [hL]; · mt_exact hL
          mt_frame)
      (by mt_start as ⟨hLc, ⟨hR', ⟨hCont, _⟩⟩⟩
          mt_specialize hCont with hLc hR'; mt_exact hCont)
  mt_start as ⟨#hC, ⟨#hEr, ⟨hR, hCont⟩⟩⟩
  mt_apply (entails_cut hcw); mt_splitl []; · mt_exact hC
  mt_intro #hW
  mt_apply h1
  mt_splitl [hR]
  · mt_splitl []; · mt_exact hW
    mt_splitl [hR]; · mt_exact hR
    mt_exact hEr
  mt_exact hCont

private theorem wpStop_m_nop_adr {stop : MtState → List Arm64.Effect → Prop}
    {i : Nat} {w : BitVec 32} {pc pc1 pc' target imm : BitVec 64} {rd : Reg} {rb : MachineRegs}
    (hget0 : mainWords[i]? = some 0xd503201f#32)
    (hget1 : mainWords[i + 1]? = some w)
    (hpc : pc = 0x10105f4#64 + BitVec.ofNat 64 (4 * i))
    (hpc1 : pc1 = 0x10105f4#64 + BitVec.ofNat 64 (4 * (i + 1)))
    (hstep0 : pc + 4#64 = pc1)
    (hdec : Arm64.decode w = some (.adr false rd imm))
    (htarg : imm = target - pc1)
    (hpc' : pc1 + 4#64 = pc') :
    iprop(codeWords (Extra := FanoutExtra) 0x10105f4#64 mainWords ∗ erasedTrace ∗
          regsOwnAt mainTid rb ∗
          (regsOwnAt mainTid (rb.writeReg64 rd target) -∗ wpStop Program.pureMem stop mainTid ⊤ pc')) ⊢
      wpStop Program.pureMem stop mainTid ⊤ pc := by
  mt_start as ⟨#hC, ⟨#hEr, ⟨hR, hCont⟩⟩⟩
  mt_apply (wpStop_m_pure hget0 hpc (by rw [evalPure_nop pc rb, hstep0]))
  mt_splitl []; · mt_exact hC
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  have hev1 : evalPureWord? pc1 w rb = some (pc', rb.writeReg64 rd target) := by
    rw [htarg] at hdec
    exact evalPureWord?_of_dec hdec rfl (by rw [AtomSep.evalPureInstr?_adr, hpc'])
  mt_apply (wpStop_m_pure hget1 hpc1 hev1)
  mt_splitl []; · mt_exact hC
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_exact hCont

private theorem wpStop_m_adrp_add {stop : MtState → List Arm64.Effect → Prop}
    {i : Nat} {w0 w1 : BitVec 32} {pc pc1 pc' target imm0 : BitVec 64} {imm1 : BitVec 12}
    {rd : Reg} {rb : MachineRegs}
    (hget0 : mainWords[i]? = some w0)
    (hget1 : mainWords[i + 1]? = some w1)
    (hpc : pc = 0x10105f4#64 + BitVec.ofNat 64 (4 * i))
    (hpc1 : pc1 = 0x10105f4#64 + BitVec.ofNat 64 (4 * (i + 1)))
    (hstep0 : pc + 4#64 = pc1)
    (hdec0 : Arm64.decode w0 = some (.adr true rd imm0))
    (hdec1 : Arm64.decode w1 = some (.addSubImm .W64 .ADD rd rd imm1 false))
    (hpage : imm0 = Arm64.Obj.pageOf target - Arm64.Obj.pageOf pc)
    (hlo : Arm64.Obj.pageOf target + imm1.zeroExtend 64 = target)
    (hrd : (rb.writeReg64 rd (Arm64.Obj.pageOf target)).readReg64 rd = Arm64.Obj.pageOf target)
    (hwr : (rb.writeReg64 rd (Arm64.Obj.pageOf target)).writeReg64 rd target = rb.writeReg64 rd target)
    (hpc' : pc1 + 4#64 = pc') :
    iprop(codeWords (Extra := FanoutExtra) 0x10105f4#64 mainWords ∗ erasedTrace ∗
          regsOwnAt mainTid rb ∗
          (regsOwnAt mainTid (rb.writeReg64 rd target) -∗ wpStop Program.pureMem stop mainTid ⊤ pc')) ⊢
      wpStop Program.pureMem stop mainTid ⊤ pc := by
  have hev0 : evalPureWord? pc w0 rb = some (pc1, rb.writeReg64 rd (Arm64.Obj.pageOf target)) := by
    rw [hpage] at hdec0
    exact evalPureWord?_of_dec hdec0 rfl (by rw [AtomSep.evalPureInstr?_adrp, hstep0])
  have hev1 : evalPureWord? pc1 w1 (rb.writeReg64 rd (Arm64.Obj.pageOf target)) = some (pc', rb.writeReg64 rd target) := by
    exact evalPureWord?_of_dec hdec1 rfl (by
      simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, readReg_W64, hrd,
        Bool.false_eq_true, ↓reduceIte, AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
        writeReg_W64, hlo, hwr, hpc'])
  mt_start as ⟨#hC, ⟨#hEr, ⟨hR, hCont⟩⟩⟩
  mt_apply (wpStop_m_pure hget0 hpc hev0)
  mt_splitl []; · mt_exact hC
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  mt_apply (wpStop_m_pure hget1 hpc1 hev1)
  mt_splitl []; · mt_exact hC
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_exact hCont

private theorem wpStop_m_bl {stop : MtState → List Arm64.Effect → Prop}
    {i : Nat} {w : BitVec 32} {pc dest retAddr imm : BitVec 64} {rb : MachineRegs}
    (hget : mainWords[i]? = some w)
    (hpc : pc = 0x10105f4#64 + BitVec.ofNat 64 (4 * i))
    (hdec : Arm64.decode w = some (.bl imm))
    (hdest : imm = dest - pc)
    (hret : pc + 4#64 = retAddr) :
    iprop(codeWords (Extra := FanoutExtra) 0x10105f4#64 mainWords ∗ erasedTrace ∗
          regsOwnAt mainTid rb ∗
          (regsOwnAt mainTid (rb.writeReg64 .x30 retAddr) -∗ wpStop Program.pureMem stop mainTid ⊤ dest)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ pc := by
  rw [hdest] at hdec
  have hev : evalPureWord? pc w rb = some (dest, rb.writeReg64 .x30 retAddr) :=
    evalPureWord?_of_dec hdec rfl (by rw [AtomSep.evalPureInstr?_branch_bl, hret]; rfl)
  exact wpStop_m_pure hget hpc hev

private theorem wpStop_m_bl_lc {stop : MtState → List Arm64.Effect → Prop}
    {i : Nat} {w : BitVec 32} {pc dest retAddr imm : BitVec 64} {rb : MachineRegs}
    (hget : mainWords[i]? = some w)
    (hpc : pc = 0x10105f4#64 + BitVec.ofNat 64 (4 * i))
    (hdec : Arm64.decode w = some (.bl imm))
    (hdest : imm = dest - pc)
    (hret : pc + 4#64 = retAddr) :
    iprop(codeWords (Extra := FanoutExtra) 0x10105f4#64 mainWords ∗ erasedTrace ∗
          regsOwnAt mainTid rb ∗
          ((£ 1 : MtIPropFor FanoutExtra) -∗ regsOwnAt mainTid (rb.writeReg64 .x30 retAddr) -∗
            wpStop Program.pureMem stop mainTid ⊤ dest)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ pc := by
  rw [hdest] at hdec
  have hev : evalPureWord? pc w rb = some (dest, rb.writeReg64 .x30 retAddr) :=
    evalPureWord?_of_dec hdec rfl (by rw [AtomSep.evalPureInstr?_branch_bl, hret]; rfl)
  exact wpStop_m_pure_lc hget hpc hev

private theorem wpStop_m_ldr64_sp {stop : MtState → List Arm64.Effect → Prop}
    {i : Nat} {w : BitVec 32} {pc pc' sp1 off v : BitVec 64} {rt : Reg} {rb : MachineRegs}
    (hget : mainWords[i]? = some w)
    (hpc : pc = 0x10105f4#64 + BitVec.ofNat 64 (4 * i))
    (hpc' : pc + 4#64 = pc')
    (hdec : Arm64.decode w = some (.ldr .W64 .W64 false rt (.Offset .sp off)))
    (hsp16 : sp1.toNat % 16 = 0) (hsp : rb.sp = sp1) :
    iprop(codeWords (Extra := FanoutExtra) 0x10105f4#64 mainWords ∗ erasedTrace ∗
          regsOwnAt mainTid rb ∗ ptsTo64 (sp1 + off) (.own 1) v ∗
          ((regsOwnAt mainTid (rb.writeReg64 rt v) ∗ ptsTo64 (sp1 + off) (.own 1) v) -∗
            wpStop Program.pureMem stop mainTid ⊤ pc')) ⊢
      wpStop Program.pureMem stop mainTid ⊤ pc := by
  have hcw := codeWords_lookup (Extra := FanoutExtra) (pc := 0x10105f4#64) (addr := pc) i hget hpc
  have hal : pc.toNat % 4 = 0 := by rw [hpc]; exact mainBase_add_mul4_mod4 i
  have hstep := wpStop_ldr64_offset (Extra := FanoutExtra) (prog := Program.pureMem) (stop := stop)
    (tid := mainTid) (E := ⊤) (pc := pc) (ea := sp1 + off) (off := off) (word := w) (v := v)
    (rn := .sp) (rt := rt) (dq := .own 1) (rb := rb)
    hal hdec (fun _ => by rw [hsp]; exact hsp16) (by change rb.sp + off = _; rw [hsp])
  rw [hpc'] at hstep
  mt_start as ⟨#hC, ⟨#hEr, ⟨hR, ⟨hM, hCont⟩⟩⟩⟩
  mt_apply (entails_cut hcw); mt_splitl []; · mt_exact hC
  mt_intro #hW
  mt_apply hstep
  mt_splitl []; · mt_exact hW
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_intro hR hM
  mt_apply hCont; mt_splitl [hR]; · mt_exact hR
  mt_exact hM

private theorem wpStop_m_ldp64_sp {stop : MtState → List Arm64.Effect → Prop}
    {i : Nat} {w : BitVec 32} {pc pc' sp1 off off2 v1 v2 : BitVec 64} {rt1 rt2 : Reg} {rb : MachineRegs}
    (hget : mainWords[i]? = some w)
    (hpc : pc = 0x10105f4#64 + BitVec.ofNat 64 (4 * i))
    (hpc' : pc + 4#64 = pc')
    (hdec : Arm64.decode w = some (.ldp .W64 false rt1 rt2 (.Offset .sp off)))
    (hsp16 : sp1.toNat % 16 = 0) (hsp : rb.sp = sp1) (hoff2 : sp1 + off + 8#64 = sp1 + off2) :
    iprop(codeWords (Extra := FanoutExtra) 0x10105f4#64 mainWords ∗ erasedTrace ∗
          regsOwnAt mainTid rb ∗ ptsTo64 (sp1 + off) (.own 1) v1 ∗ ptsTo64 (sp1 + off2) (.own 1) v2 ∗
          ((regsOwnAt mainTid ((rb.writeReg64 rt1 v1).writeReg64 rt2 v2) ∗
            ptsTo64 (sp1 + off) (.own 1) v1 ∗ ptsTo64 (sp1 + off2) (.own 1) v2) -∗
            wpStop Program.pureMem stop mainTid ⊤ pc')) ⊢
      wpStop Program.pureMem stop mainTid ⊤ pc := by
  have hcw := codeWords_lookup (Extra := FanoutExtra) (pc := 0x10105f4#64) (addr := pc) i hget hpc
  have hal : pc.toNat % 4 = 0 := by rw [hpc]; exact mainBase_add_mul4_mod4 i
  have hstep := wpStop_ldp64_offset (Extra := FanoutExtra) (prog := Program.pureMem) (stop := stop)
    (tid := mainTid) (E := ⊤) (pc := pc) (ea := sp1 + off) (off := off) (word := w) (v1 := v1) (v2 := v2)
    (rn := .sp) (rt1 := rt1) (rt2 := rt2) (dq := .own 1) (rb := rb)
    hal hdec (fun _ => by rw [hsp]; exact hsp16) (by change rb.sp + off = _; rw [hsp])
  rw [hpc', hoff2] at hstep
  mt_start as ⟨#hC, ⟨#hEr, ⟨hR, ⟨hM1, ⟨hM2, hCont⟩⟩⟩⟩⟩
  mt_apply (entails_cut hcw); mt_splitl []; · mt_exact hC
  mt_intro #hW
  mt_apply hstep
  mt_splitl []; · mt_exact hW
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM1]; · mt_exact hM1
  mt_splitl [hM2]; · mt_exact hM2
  mt_intro hR hM1 hM2
  mt_apply hCont; mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM1]; · mt_exact hM1
  mt_exact hM2

private theorem wpStop_m_stp64_sp {stop : MtState → List Arm64.Effect → Prop}
    {i : Nat} {w : BitVec 32} {pc pc' sp1 off off2 old1 old2 val1 val2 : BitVec 64}
    {rt1 rt2 : Reg} {rb : MachineRegs} {r : ExclRes}
    (hget : mainWords[i]? = some w)
    (hpc : pc = 0x10105f4#64 + BitVec.ofNat 64 (4 * i))
    (hpc' : pc + 4#64 = pc')
    (hdec : Arm64.decode w = some (.stp .W64 rt1 rt2 (.Offset .sp off)))
    (hsp16 : sp1.toNat % 16 = 0) (hsp : rb.sp = sp1)
    (hoff2 : sp1 + off + 8#64 = sp1 + off2)
    (h1 : rb.readReg64 rt1 = val1) (h2 : rb.readReg64 rt2 = val2) :
    iprop(codeWords (Extra := FanoutExtra) 0x10105f4#64 mainWords ∗ erasedTrace ∗
          regsOwnAt mainTid rb ∗ exclMonAt mainTid r ∗
          ptsTo64 (sp1 + off) (.own 1) old1 ∗ ptsTo64 (sp1 + off2) (.own 1) old2 ∗
          ((regsOwnAt mainTid rb ∗ exclMonAt mainTid none ∗
            ptsTo64 (sp1 + off) (.own 1) val1 ∗ ptsTo64 (sp1 + off2) (.own 1) val2) -∗
            wpStop Program.pureMem stop mainTid ⊤ pc')) ⊢
      wpStop Program.pureMem stop mainTid ⊤ pc := by
  have hcw := codeWords_lookup (Extra := FanoutExtra) (pc := 0x10105f4#64) (addr := pc) i hget hpc
  have hal : pc.toNat % 4 = 0 := by rw [hpc]; exact mainBase_add_mul4_mod4 i
  have hstep := wpStop_stp64_offset (Extra := FanoutExtra) (prog := Program.pureMem) (stop := stop)
    (tid := mainTid) (E := ⊤) (pc := pc) (ea := sp1 + off) (off := off) (word := w)
    (old1 := old1) (old2 := old2) (rn := .sp) (rt1 := rt1) (rt2 := rt2) (rb := rb) (r := r)
    hal hdec (fun _ => by rw [hsp]; exact hsp16) (by change rb.sp + off = _; rw [hsp])
  rw [hpc', hoff2, h1, h2] at hstep
  mt_start as ⟨#hC, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hM1, ⟨hM2, hCont⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut hcw); mt_splitl []; · mt_exact hC
  mt_intro #hW
  mt_apply hstep
  mt_splitl []; · mt_exact hW
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hM1]; · mt_exact hM1
  mt_splitl [hM2]; · mt_exact hM2
  mt_intro hR hEx hM1 hM2
  mt_apply hCont; mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hM1]; · mt_exact hM1
  mt_exact hM2

private theorem wpStop_m_ldrb_regOff {stop : MtState → List Arm64.Effect → Prop}
    {i : Nat} {w : BitVec 32} {pc pc' ea : BitVec 64} {b : BitVec 8}
    {rn rm rt : Reg} {rb : MachineRegs}
    (hget : mainWords[i]? = some w)
    (hpc : pc = 0x10105f4#64 + BitVec.ofNat 64 (4 * i))
    (hpc' : pc + 4#64 = pc')
    (hdec : Arm64.decode w = some (.ldr .W32 .W8 false rt (.RegOffset rn rm .UXTX 0)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + rb.readReg64 rm = ea) :
    iprop(codeWords (Extra := FanoutExtra) 0x10105f4#64 mainWords ∗ erasedTrace ∗
          regsOwnAt mainTid rb ∗ ptsToBytes ea (.own 1) [b] ∗
          ((regsOwnAt mainTid (rb.writeReg64 rt (b.zeroExtend 64)) ∗ ptsToBytes ea (.own 1) [b]) -∗
            wpStop Program.pureMem stop mainTid ⊤ pc')) ⊢
      wpStop Program.pureMem stop mainTid ⊤ pc := by
  have hcw := codeWords_lookup (Extra := FanoutExtra) (pc := 0x10105f4#64) (addr := pc) i hget hpc
  have hal : pc.toNat % 4 = 0 := by rw [hpc]; exact mainBase_add_mul4_mod4 i
  have hstep := wpStop_ldrb_regOff (Extra := FanoutExtra) (prog := Program.pureMem) (stop := stop)
    (tid := mainTid) (E := ⊤) (pc := pc) (ea := ea) (word := w) (b := b)
    (rn := rn) (rm := rm) (rt := rt) (dq := .own 1) (rb := rb) hal hdec hrn hea
  have htr : ((b.zeroExtend 64).truncate 32).zeroExtend 64 = b.zeroExtend 64 := by bv_omega
  rw [hpc', writeReg_W32, htr] at hstep
  mt_start as ⟨#hC, ⟨#hEr, ⟨hR, ⟨hM, hCont⟩⟩⟩⟩
  mt_apply (entails_cut hcw); mt_splitl []; · mt_exact hC
  mt_intro #hW
  mt_apply hstep
  mt_splitl []; · mt_exact hW
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_intro hR hM
  mt_apply hCont; mt_splitl [hR]; · mt_exact hR
  mt_exact hM

private theorem wpStop_m_strb_regOff {stop : MtState → List Arm64.Effect → Prop}
    {i : Nat} {w : BitVec 32} {pc pc' ea : BitVec 64} {old val : BitVec 8}
    {rn rm rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (hget : mainWords[i]? = some w)
    (hpc : pc = 0x10105f4#64 + BitVec.ofNat 64 (4 * i))
    (hpc' : pc + 4#64 = pc')
    (hdec : Arm64.decode w = some (.str .W8 rt (.RegOffset rn rm .UXTX 0)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + rb.readReg64 rm = ea)
    (hrt : (rb.readReg64 rt).truncate 8 = val) :
    iprop(codeWords (Extra := FanoutExtra) 0x10105f4#64 mainWords ∗ erasedTrace ∗
          regsOwnAt mainTid rb ∗ exclMonAt mainTid r ∗ ptsToBytes ea (.own 1) [old] ∗
          ((regsOwnAt mainTid rb ∗ exclMonAt mainTid none ∗ ptsToBytes ea (.own 1) [val]) -∗
            wpStop Program.pureMem stop mainTid ⊤ pc')) ⊢
      wpStop Program.pureMem stop mainTid ⊤ pc := by
  have hcw := codeWords_lookup (Extra := FanoutExtra) (pc := 0x10105f4#64) (addr := pc) i hget hpc
  have hal : pc.toNat % 4 = 0 := by rw [hpc]; exact mainBase_add_mul4_mod4 i
  have hstep := wpStop_strb_regOff (Extra := FanoutExtra) (prog := Program.pureMem) (stop := stop)
    (tid := mainTid) (E := ⊤) (pc := pc) (ea := ea) (word := w) (old := old)
    (rn := rn) (rm := rm) (rt := rt) (rb := rb) (r := r) hal hdec hrn hea
  rw [hpc', hrt] at hstep
  mt_start as ⟨#hC, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hM, hCont⟩⟩⟩⟩⟩
  mt_apply (entails_cut hcw); mt_splitl []; · mt_exact hC
  mt_intro #hW
  mt_apply hstep
  mt_splitl []; · mt_exact hW
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hM]; · mt_exact hM
  mt_intro hR hEx hM
  mt_apply hCont; mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_exact hM

private theorem wpStop_m_str32_regOff {stop : MtState → List Arm64.Effect → Prop}
    {i : Nat} {w : BitVec 32} {pc pc' ea : BitVec 64} {old val : BitVec 32}
    {rn rm rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (hget : mainWords[i]? = some w)
    (hpc : pc = 0x10105f4#64 + BitVec.ofNat 64 (4 * i))
    (hpc' : pc + 4#64 = pc')
    (hdec : Arm64.decode w = some (.str .W32 rt (.RegOffset rn rm .UXTX 2)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + (rb.readReg64 rm <<< 2) = ea)
    (hrt : (rb.readReg64 rt).truncate 32 = val) :
    iprop(codeWords (Extra := FanoutExtra) 0x10105f4#64 mainWords ∗ erasedTrace ∗
          regsOwnAt mainTid rb ∗ exclMonAt mainTid r ∗ ptsTo32 ea (.own 1) old ∗
          ((regsOwnAt mainTid rb ∗ exclMonAt mainTid none ∗ ptsTo32 ea (.own 1) val) -∗
            wpStop Program.pureMem stop mainTid ⊤ pc')) ⊢
      wpStop Program.pureMem stop mainTid ⊤ pc := by
  have hcw := codeWords_lookup (Extra := FanoutExtra) (pc := 0x10105f4#64) (addr := pc) i hget hpc
  have hal : pc.toNat % 4 = 0 := by rw [hpc]; exact mainBase_add_mul4_mod4 i
  have hstep := wpStop_str32_regOff (Extra := FanoutExtra) (prog := Program.pureMem) (stop := stop)
    (tid := mainTid) (E := ⊤) (pc := pc) (ea := ea) (word := w) (old := old)
    (rn := rn) (rm := rm) (rt := rt) (rb := rb) (r := r) hal hdec hrn hea
  rw [hpc', hrt] at hstep
  mt_start as ⟨#hC, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hM, hCont⟩⟩⟩⟩⟩
  mt_apply (entails_cut hcw); mt_splitl []; · mt_exact hC
  mt_intro #hW
  mt_apply hstep
  mt_splitl []; · mt_exact hW
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hM]; · mt_exact hM
  mt_intro hR hEx hM
  mt_apply hCont; mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_exact hM

private theorem wpStop_m_ldr32_postIdx {stop : MtState → List Arm64.Effect → Prop}
    {i : Nat} {w : BitVec 32} {pc pc' ea off : BitVec 64} {v : BitVec 32}
    {rn rt : Reg} {rb : MachineRegs}
    (hget : mainWords[i]? = some w)
    (hpc : pc = 0x10105f4#64 + BitVec.ofNat 64 (4 * i))
    (hpc' : pc + 4#64 = pc')
    (hdec : Arm64.decode w = some (.ldr .W32 .W32 false rt (.PostIndex rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea) :
    iprop(codeWords (Extra := FanoutExtra) 0x10105f4#64 mainWords ∗ erasedTrace ∗
          regsOwnAt mainTid rb ∗ ptsTo32 ea (.own 1) v ∗
          ((regsOwnAt mainTid ((rb.writeReg64 rn (ea + off)).writeReg64 rt (v.zeroExtend 64)) ∗
            ptsTo32 ea (.own 1) v) -∗
            wpStop Program.pureMem stop mainTid ⊤ pc')) ⊢
      wpStop Program.pureMem stop mainTid ⊤ pc := by
  have hcw := codeWords_lookup (Extra := FanoutExtra) (pc := 0x10105f4#64) (addr := pc) i hget hpc
  have hal : pc.toNat % 4 = 0 := by rw [hpc]; exact mainBase_add_mul4_mod4 i
  have hstep := wpStop_ldr32_postIdx (Extra := FanoutExtra) (prog := Program.pureMem) (stop := stop)
    (tid := mainTid) (E := ⊤) (pc := pc) (ea := ea) (off := off) (word := w) (v := v)
    (rn := rn) (rt := rt) (dq := .own 1) (rb := rb) hal hdec hrn hea
  have htr : ((v.zeroExtend 64).truncate 32).zeroExtend 64 = v.zeroExtend 64 := by bv_omega
  rw [hpc', writeReg_W32, htr] at hstep
  mt_start as ⟨#hC, ⟨#hEr, ⟨hR, ⟨hM, hCont⟩⟩⟩⟩
  mt_apply (entails_cut hcw); mt_splitl []; · mt_exact hC
  mt_intro #hW
  mt_apply hstep
  mt_splitl []; · mt_exact hW
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_intro hR hM
  mt_apply hCont; mt_splitl [hR]; · mt_exact hR
  mt_exact hM

-- RegProj-based `evalPureWord?` evaluators (zero `writeGpr` unfolding)
private theorem evalPure_addImm64 {pc pc' : BitVec 64} {w : BitVec 32}
    {rd : Reg} (rn : Reg) (imm : BitVec 12) (sh : Bool) {rb : MachineRegs} {a v : BitVec 64}
    (hdec : Arm64.decode w = some (.addSubImm .W64 .ADD rd rn imm sh))
    (hpc : pc + 4#64 = pc') (hrn : rb.readReg64 rn = a)
    (hv : a + (if sh then imm.zeroExtend 64 <<< 12 else imm.zeroExtend 64) = v) :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd v) := by
  exact evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, readReg_W64, hrn,
      AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, writeReg_W64, hv, hpc])

private theorem evalPure_subImm64 {pc pc' : BitVec 64} {w : BitVec 32}
    {rd : Reg} (rn : Reg) (imm : BitVec 12) {rb : MachineRegs} {a v : BitVec 64}
    (hdec : Arm64.decode w = some (.addSubImm .W64 .SUB rd rn imm false))
    (hpc : pc + 4#64 = pc') (hrn : rb.readReg64 rn = a) (hv : a - imm.zeroExtend 64 = v) :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd v) := by
  exact evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, readReg_W64, hrn,
      Bool.false_eq_true, ↓reduceIte, AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
      writeReg_W64, hv, hpc])

private theorem evalPure_subsImm64 {pc pc' : BitVec 64} {w : BitVec 32}
    {rd : Reg} (rn : Reg) (imm : BitVec 12) {rb : MachineRegs} {a v : BitVec 64}
    (hdec : Arm64.decode w = some (.addSubImm .W64 .SUBS rd rn imm false))
    (hpc : pc + 4#64 = pc') (hrn : rb.readReg64 rn = a) (hv : a - imm.zeroExtend 64 = v) :
    evalPureWord? pc w rb = some (pc', (rb.writeReg64 rd v).setPState (AtomSep.subPState a (imm.zeroExtend 64))) := by
  exact evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, readReg_W64, hrn,
      Bool.false_eq_true, ↓reduceIte, AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
      writeReg_W64, hv, hpc])

private theorem evalPure_mov64 {pc pc' : BitVec 64} {w : BitVec 32}
    {rd : Reg} (rm : Reg) {rb : MachineRegs} {v : BitVec 64}
    (hdec : Arm64.decode w = some (.logicalShift .W64 .ORR rd .xzr rm .LSL 0))
    (hpc : pc + 4#64 = pc') (hrm : rb.readReg64 rm = v) :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd v) := by
  have hsh : Arm64.shiftVal .W64 v .LSL 0 = v := by
    simp only [Arm64.shiftVal, Arm64.shift64, Nat.zero_mod, BitVec.shiftLeft_zero]
  exact evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      readReg_W64, readReg64_xzr, hrm, hsh, BitVec.zero_or, Bool.false_eq_true, ↓reduceIte,
      AtomSep.applyOptPState, writeReg_W64, hpc])

private theorem evalPure_mov32_zero {pc pc' : BitVec 64} {w : BitVec 32}
    {rd : Reg} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.logicalShift .W32 .ORR rd .xzr .xzr .LSL 0))
    (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd 0#64) := by
  have hsh : Arm64.shiftVal .W32 0#64 .LSL 0 = 0#64 := rfl
  exact evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      readReg_W32, readReg64_xzr,
      show (0#64 : BitVec 64).truncate 32 = 0#32 from rfl,
      show (0#32 : BitVec 32).zeroExtend 64 = 0#64 from rfl,
      hsh, BitVec.zero_or, Bool.false_eq_true, ↓reduceIte, AtomSep.applyOptPState,
      writeReg_W32, hpc])

private theorem evalPure_movz32 {pc pc' : BitVec 64} {w : BitVec 32}
    {rd : Reg} (imm : BitVec 16) (sh : Nat) {rb : MachineRegs} {v : BitVec 64}
    (hdec : Arm64.decode w = some (.moveWide .W32 .MOVZ rd imm sh))
    (hpc : pc + 4#64 = pc') (hv : ((imm.zeroExtend 64 <<< sh).truncate 32).zeroExtend 64 = v) :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd v) := by
  exact evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure, writeReg_W32, hv, hpc])

private theorem evalPure_addReg64 {pc pc' : BitVec 64} {w : BitVec 32}
    {rd : Reg} (rn rm : Reg) {rb : MachineRegs} {a b v : BitVec 64}
    (hdec : Arm64.decode w = some (.addSubShift .W64 .ADD rd rn rm .LSL 0))
    (hpc : pc + 4#64 = pc') (hrn : rb.readReg64 rn = a) (hrm : rb.readReg64 rm = b)
    (hv : a + b = v) :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd v) := by
  have hsh : Arm64.shiftVal .W64 b .LSL 0 = b := by
    simp only [Arm64.shiftVal, Arm64.shift64, Nat.zero_mod, BitVec.shiftLeft_zero]
  exact evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, readReg_W64, hrn, hrm, hsh,
      AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, writeReg_W64, hv, hpc])

private theorem evalPure_cmp64 {pc pc' : BitVec 64} {w : BitVec 32}
    (rn rm : Reg) {rb : MachineRegs} {a b : BitVec 64}
    (hdec : Arm64.decode w = some (.addSubShift .W64 .SUBS .xzr rn rm .LSL 0))
    (hpc : pc + 4#64 = pc') (hrn : rb.readReg64 rn = a) (hrm : rb.readReg64 rm = b) :
    evalPureWord? pc w rb = some (pc', rb.setPState (AtomSep.subPState a b)) := by
  have hsh : Arm64.shiftVal .W64 b .LSL 0 = b := by
    simp only [Arm64.shiftVal, Arm64.shift64, Nat.zero_mod, BitVec.shiftLeft_zero]
  exact evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, readReg_W64, hrn, hrm, hsh,
      AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, writeReg_W64, writeReg64_xzr, hpc])

private theorem evalPure_cmp32 {pc pc' : BitVec 64} {w : BitVec 32}
    (rn rm : Reg) {rb : MachineRegs} {a b : BitVec 32}
    (hdec : Arm64.decode w = some (.addSubShift .W32 .SUBS .xzr rn rm .LSL 0))
    (hpc : pc + 4#64 = pc') (hrn : (rb.readReg64 rn).truncate 32 = a)
    (hrm : (rb.readReg64 rm).truncate 32 = b) :
    evalPureWord? pc w rb = some (pc', rb.setPState (AtomSep.subPState a b)) := by
  have htr : (b.zeroExtend 64).truncate 32 = b := by bv_omega
  have hsh : Arm64.shiftVal .W32 (b.zeroExtend 64) .LSL 0 = b.zeroExtend 64 := by
    simp only [Arm64.shiftVal, Arm64.shift32, Nat.zero_mod, BitVec.shiftLeft_zero, htr]
  have htra : (a.zeroExtend 64).truncate 32 = a := by bv_omega
  exact evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, readReg_W32, hrn, hrm,
      hsh, htra, htr, AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, writeReg_W32,
      writeReg64_xzr, hpc])

private theorem evalPure_csel64_CC {pc pc' : BitVec 64} {w : BitVec 32}
    {rd : Reg} (rn rm : Reg) {rb : MachineRegs} {a b : BitVec 64}
    (hdec : Arm64.decode w = some (.condSelect .W64 .CSEL rd rn rm .CC))
    (hpc : pc + 4#64 = pc') (hp : rb.pstate = AtomSep.subPState a b)
    (hrn : rb.readReg64 rn = a) (hrm : rb.readReg64 rm = b) :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd (if a.ult b then a else b)) := by
  have hcc : Arm64.ConditionHolds .CC (AtomSep.subPState a b) = a.ult b := by
    rw [AtomSep.conditionHolds_CC_subPState]; rfl
  exact evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalCondSelectPure, readReg_W64, hp, hcc,
      hrn, hrm, writeReg_W64, hpc])

private theorem evalPure_lsr64 {pc pc' : BitVec 64} {w : BitVec 32}
    {rd : Reg} (rn : Reg) (sh : Nat) {rb : MachineRegs} {a v : BitVec 64}
    (hdec : Arm64.decode w = some (.bitfield .W64 .UBFM rd rn sh 63))
    (hsh : sh < 64) (hpc : pc + 4#64 = pc') (hrn : rb.readReg64 rn = a)
    (hv : a >>> sh = v) :
    evalPureWord? pc w rb = some (pc', rb.writeReg64 rd v) := by
  exact evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalBitfieldPure, readReg_W64, hrn,
      AtomSep.BV.evalBitfield_W64_UBFM_lsr _ _ sh hsh, writeReg_W64, hv, hpc])

private theorem evalPure_bCondNE {pc pc' : BitVec 64} (off : BitVec 64) {w : BitVec 32}
    {rb : MachineRegs} {n : Nat} {a b : BitVec n} (taken : Bool)
    (hdec : Arm64.decode w = some (.bCond .NE off))
    (hp : rb.pstate = AtomSep.subPState a b)
    (ht : (a != b) = taken)
    (hpc : (if taken = true then pc + off else pc + 4#64) = pc') :
    evalPureWord? pc w rb = some (pc', rb) := by
  exact evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, hp, AtomSep.conditionHolds_NE_subPState, ht, hpc])

private theorem evalPure_bCondCS_false {pc pc' : BitVec 64} (off : BitVec 64) {w : BitVec 32}
    {rb : MachineRegs} {a b : BitVec 64}
    (hdec : Arm64.decode w = some (.bCond .CS off))
    (hp : rb.pstate = AtomSep.subPState a b)
    (hnotle : ¬ (b.toNat ≤ a.toNat)) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc w rb = some (pc', rb) := by
  have hcs : Arm64.ConditionHolds .CS (AtomSep.subPState a b) = false := by
    rw [AtomSep.conditionHolds_CS_subPState]
    exact decide_eq_false hnotle
  exact evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, hp, hcs, Bool.false_eq_true, ↓reduceIte, hpc])

private theorem evalPure_cbz64 {pc pc' : BitVec 64} (off : BitVec 64) {w : BitVec 32}
    (isNz : Bool) (rt : Reg) {rb : MachineRegs} {v : BitVec 64} (taken : Bool)
    (hdec : Arm64.decode w = some (.cbz .W64 isNz rt off))
    (hrt : rb.readReg64 rt = v)
    (ht : (if isNz then (v == 0#64) != true else v == 0#64) = taken)
    (hpc : (if taken = true then pc + off else pc + 4#64) = pc') :
    evalPureWord? pc w rb = some (pc', rb) := by
  exact evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, readReg_W64, hrt, ht, hpc])

private theorem evalPure_cbz32 {pc pc' : BitVec 64} (off : BitVec 64) {w : BitVec 32}
    (isNz : Bool) (rt : Reg) {rb : MachineRegs} (v64 : BitVec 64)
    (hdec : Arm64.decode w = some (.cbz .W32 isNz rt off))
    (hrt : rb.readReg64 rt = v64)
    (hpc : (if (if isNz then ((v64.truncate 32).zeroExtend 64 == 0#64) != true
                else (v64.truncate 32).zeroExtend 64 == 0#64) = true
            then pc + off else pc + 4#64) = pc') :
    evalPureWord? pc w rb = some (pc', rb) := by
  exact evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, readReg_W32, hrt]
    exact congrArg some (Prod.ext hpc rfl))

private theorem evalPure_ret {pc retPc : BitVec 64} {w : BitVec 32} {rb : MachineRegs}
    (hdec : Arm64.decode w = some (.ret .x30)) (hx30 : rb.x30 = retPc) :
    evalPureWord? pc w rb = some (retPc, rb) := by
  exact evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, readReg64_x30, hx30])

-- Hoisted repeated pure-step lemmas (decoded once instead of per call-site)
private theorem ev_mov_x0_x20 {pc pc' : BitVec 64} {rb : MachineRegs} {v : BitVec 64}
    (hpc : pc + 4#64 = pc') (hrm : rb.readReg64 .x20 = v) :
    evalPureWord? pc 0xaa1403e0#32 rb = some (pc', rb.writeReg64 .x0 v) :=
  evalPure_mov64 .x20 (by decide) hpc hrm

private theorem ev_mov_x2_64 {pc pc' : BitVec 64} {rb : MachineRegs}
    (hpc : pc + 4#64 = pc') :
    evalPureWord? pc 0x52800802#32 rb = some (pc', rb.writeReg64 .x2 64#64) :=
  evalPure_movz32 0x40#16 0 (by decide) hpc rfl

private theorem ev_add_x1_sp8 {pc pc' : BitVec 64} {rb : MachineRegs} {a v : BitVec 64}
    (hpc : pc + 4#64 = pc') (hrn : rb.readReg64 .sp = a) (hv : a + 8#64 = v) :
    evalPureWord? pc 0x910023e1#32 rb = some (pc', rb.writeReg64 .x1 v) :=
  evalPure_addImm64 .sp 8#12 false (by decide) hpc hrn hv

private theorem ev_mov_x21_xzr {pc pc' : BitVec 64} {rb : MachineRegs}
    (hpc : pc + 4#64 = pc') :
    evalPureWord? pc 0xaa1f03f5#32 rb = some (pc', rb.writeReg64 .x21 0#64) :=
  evalPure_mov64 .xzr (by decide) hpc rfl

private theorem ev_cbz_x23_54 {pc pc' : BitVec 64} {rb : MachineRegs} {v : BitVec 64}
    (taken : Bool) (hrt : rb.readReg64 .x23 = v)
    (ht : (v == 0#64) = taken)
    (hpc : (if taken = true then pc + 0x54#64 else pc + 4#64) = pc') :
    evalPureWord? pc 0xb40002b7#32 rb = some (pc', rb) :=
  evalPure_cbz64 0x54#64 false .x23 taken (by decide) hrt ht hpc

private theorem ev_cbz_w0_54 {pc pc' : BitVec 64} {rb : MachineRegs} (v64 : BitVec 64)
    (hrt : rb.readReg64 .x0 = v64)
    (hpc : (if ((v64.truncate 32).zeroExtend 64 == 0#64) = true
            then pc + 0x54#64 else pc + 4#64) = pc') :
    evalPureWord? pc 0x340002a0#32 rb = some (pc', rb) :=
  evalPure_cbz32 0x54#64 false .x0 v64 (by decide) hrt hpc

private theorem ev_cbnz_w0_m30 {pc pc' : BitVec 64} {rb : MachineRegs} (v64 : BitVec 64)
    (hrt : rb.readReg64 .x0 = v64)
    (hpc : (if (((v64.truncate 32).zeroExtend 64 == 0#64) != true) = true
            then pc + (-0x30#64) else pc + 4#64) = pc') :
    evalPureWord? pc 0x35fffe80#32 rb = some (pc', rb) :=
  evalPure_cbz32 (-0x30#64) true .x0 v64 (by decide) hrt hpc

private theorem ev_bne_m30 {pc pc' : BitVec 64} {rb : MachineRegs} {n : Nat} {a b : BitVec n}
    (taken : Bool) (hp : rb.pstate = AtomSep.subPState a b)
    (ht : (a != b) = taken)
    (hpc : (if taken = true then pc + (-0x30#64) else pc + 4#64) = pc') :
    evalPureWord? pc 0x54fffe81#32 rb = some (pc', rb) :=
  evalPure_bCondNE (-0x30#64) taken (by decide) hp ht hpc

private theorem ev_cbnz_x23_m34 {pc pc' : BitVec 64} {rb : MachineRegs} {v : BitVec 64}
    (taken : Bool) (hrt : rb.readReg64 .x23 = v)
    (ht : ((v == 0#64) != true) = taken)
    (hpc : (if taken = true then pc + (-0x34#64) else pc + 4#64) = pc') :
    evalPureWord? pc 0xb5fffe77#32 rb = some (pc', rb) :=
  evalPure_cbz64 (-0x34#64) true .x23 taken (by decide) hrt ht hpc

/-! ## 3. Parametric `c_main` Loop & Stage Helpers -/

section ParametricMain

variable (rt : MiniThreadRTIface FanoutExtra fanoutAddrs)

private theorem c_main_spawn_iter
    {stop : MtState → List Arm64.Effect → Prop}
    {γ : FanoutHandle} {γWg : rt.WgHandle}
    {dataBytes : List (BitVec 8)} {len nchunks : Nat}
    {dqW : DFrac} (w : Fin 4)
    {rb : MachineRegs} {r : ExclRes} {stkBs : List (BitVec 8)}
    (hlen_le : len ≤ 65536) (hdlen : dataBytes.length = 65536)
    (hnchunks : nchunks ≤ 64) (hnchunks_len : ∀ i, i < nchunks → i * 1024 < len)
    (hx20 : rb.x20 = 0x1020870#64)
    (hx21 : rb.x21 = 0x1031480#64 + BitVec.ofNat 64 ((w.val + 1) * 8192))
    (hx22 : rb.x22 = 0x1010578#64)
    (hx23 : rb.x23 = BitVec.ofNat 64 (4 - w.val))
    (hstk : stkBs.length = 8192) :
    iprop(MainCtx rt γ γWg dataBytes len nchunks ∗
          (singleThread (.own 1) ∨ multiThreaded) ∗
          regsOwnAt mainTid rb ∗ exclMonAt mainTid r ∗
          tpidrOwnAt mainTid .discard 0#64 ∗
          ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
          ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
          rt.WgAdder γWg w.val ∗
          ptsToBytes (0x1031480#64 + BitVec.ofNat 64 (w.val * 8192)) (.own 1) stkBs ∗
          ptsToBytes 0x1020874#64 dqW dataBytes ∗
          ghostHalf (γ.workerGName w) 0 ∗
          (∀ rb' : MachineRegs,
            ⌜rb'.sp = rb.sp ∧ rb'.x19 = rb.x19 ∧ rb'.x20 = 0x1020870#64 ∧
             rb'.x21 = 0x1031480#64 + BitVec.ofNat 64 ((w.val + 2) * 8192) ∧
             rb'.x22 = 0x1010578#64 ∧ rb'.x23 = BitVec.ofNat 64 (3 - w.val)⌝ -∗
            multiThreaded -∗ regsOwnAt mainTid rb' -∗ exclMonAt mainTid none -∗
            tpidrOwnAt mainTid .discard 0#64 -∗
            ownMtFrag (atTid mainTid (fragSigAltStack {})) -∗
            ownMtFrag (atTid mainTid (fragSigMask 0#64)) -∗
            rt.WgAdder γWg (w.val + 1) -∗
            wpStop Program.pureMem stop mainTid ⊤
              (if w.val < 3 then 0x10105f4#64 + 0x7c#64 else 0x10105f4#64 + 0xa4#64))) ⊢
      wpStop Program.pureMem stop mainTid ⊤ (0x10105f4#64 + 0x7c#64) := by
  have hCtxU : MainCtx rt γ γWg dataBytes len nchunks ⊢
      iprop(codeWords (Extra := FanoutExtra) 0x10105f4#64 mainWords ∗
            FanoutCtx rt γ γWg dataBytes len nchunks ∗
            rt.RuntimeCode ∗
            rt.WaitGroup N_wg 0x1020870#64 γWg 4 (workerPost γ nchunks) ∗
            erasedTrace) := by
    unfold MainCtx
    mt_start as ⟨#hM, #hF⟩
    mt_apply (entails_cut (A := FanoutCtx rt γ γWg dataBytes len nchunks)
      (B := iprop(workerCode ∗ rt.RuntimeCode ∗
            rt.Chan N_jobs_mu N_jobs_seq 0x1020820#64 0x1030878#64 64 (jobsGhost γ 0x1020874#64 len nchunks) ∗
            rt.Chan N_res_mu N_res_seq 0x1020848#64 0x1030e78#64 64 (resGhost γ dataBytes len nchunks) ∗
            rt.WaitGroup N_wg 0x1020870#64 γWg 4 (workerPost γ nchunks) ∗
            AcctInv N_acct γ nchunks ∗ erasedTrace)) (by rw [fanoutCtx_eq]))
    mt_splitl []; · mt_exact hF
    mt_intro ⟨#u1, ⟨#hRT, ⟨#u2, ⟨#u3, ⟨#hWg, ⟨#u4, #hEr⟩⟩⟩⟩⟩⟩
    mt_splitl []; · mt_exact hM
    mt_splitl []; · mt_exact hF
    mt_splitl []; · mt_exact hRT
    mt_splitl []; · mt_exact hWg
    mt_exact hEr
  mt_start as ⟨#hMCtx, ⟨hTh, ⟨hR, ⟨hEx, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hAdd, ⟨hStk, ⟨hData, ⟨hWG, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut hCtxU); mt_splitl []; · mt_exact hMCtx
  mt_intro ⟨#hCode, ⟨#hCtx, ⟨#hRT, ⟨#hWg, #hEr⟩⟩⟩⟩
  -- +0x7c: mov x0, x20
  let rb1 : MachineRegs := rb.writeReg64 .x0 0x1020870#64
  mt_apply (wpStop_m_pure (i := 31) (pc' := 0x10105f4#64 + 0x80#64) (rb := rb) (rb' := rb1)
    rfl rfl (ev_mov_x0_x20 rfl (by reg_proj [hx20])))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x80: mov w1, #1
  let rb2 : MachineRegs := rb1.writeReg64 .x1 1#64
  mt_apply (wpStop_m_pure (i := 32) (pc' := 0x10105f4#64 + 0x84#64) (rb := rb1) (rb' := rb2)
    rfl rfl (evalPure_movz32 1#16 0 (by decide) rfl rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x84: bl mt_wg_add
  mt_apply (wpStop_m_bl (i := 33) (dest := 0x10102d0#64) (retAddr := 0x10105f4#64 + 0x88#64)
    (rb := rb2) rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- Call mt_wg_add(&g_wg, 1)
  let rb2ret : MachineRegs := rb2.writeReg64 .x30 (0x10105f4#64 + 0x88#64)
  mt_apply (rt.wg_add_one_spec (N := N_wg) (E := ⊤) (pc := 0x10102d0#64) (wg := 0x1020870#64)
    (γ := γWg) (M := 4) (k := w.val) (Q := workerPost γ nchunks)
    (rb := rb2ret) (r := r)
    rfl (Namespace.sub_top _) (by reg_proj [rb2ret, rb2, rb1]) (by reg_proj [rb2ret, rb2]; rfl) w.isLt)
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hWg
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hAdd]; · mt_exact hAdd
  mt_intro %rb3 %hpcr3 hR hEx hAdd' hWTok
  rw [show rb2ret.x30 = 0x10105f4#64 + 0x88#64 by reg_proj [rb2ret]]
  have hsp3 : rb3.sp = rb.sp := by rw [hpcr3.2.2.2.2.2.2.2.2.2.2.2.2]; reg_proj [rb2ret, rb2, rb1]
  have hx19_3 : rb3.x19 = rb.x19 := by rw [hpcr3.1]; reg_proj [rb2ret, rb2, rb1]
  have hx20_3 : rb3.x20 = 0x1020870#64 := by rw [hpcr3.2.1]; reg_proj [rb2ret, rb2, rb1, hx20]
  have hx21_3 : rb3.x21 = 0x1031480#64 + BitVec.ofNat 64 ((w.val + 1) * 8192) := by
    rw [hpcr3.2.2.1]; reg_proj [rb2ret, rb2, rb1, hx21]
  have hx22_3 : rb3.x22 = 0x1010578#64 := by rw [hpcr3.2.2.2.1]; reg_proj [rb2ret, rb2, rb1, hx22]
  have hx23_3 : rb3.x23 = BitVec.ofNat 64 (4 - w.val) := by rw [hpcr3.2.2.2.2.1]; reg_proj [rb2ret, rb2, rb1, hx23]
  -- +0x88: mov x0, x22
  let rb4 : MachineRegs := rb3.writeReg64 .x0 0x1010578#64
  mt_apply (wpStop_m_pure (i := 34) (pc' := 0x10105f4#64 + 0x8c#64) (rb := rb3) (rb' := rb4)
    rfl rfl (evalPure_mov64 .x22 (by decide) rfl (by reg_proj [hx22_3])))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x8c: mov x1, xzr
  let rb5 : MachineRegs := rb4.writeReg64 .x1 0#64
  mt_apply (wpStop_m_pure (i := 35) (pc' := 0x10105f4#64 + 0x90#64) (rb := rb4) (rb' := rb5)
    rfl rfl (evalPure_mov64 .xzr (by decide) rfl rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x90: mov x2, x21
  let stackTop : BitVec 64 := 0x1031480#64 + BitVec.ofNat 64 ((w.val + 1) * 8192)
  let rb6 : MachineRegs := rb5.writeReg64 .x2 stackTop
  mt_apply (wpStop_m_pure (i := 36) (pc' := 0x10105f4#64 + 0x94#64) (rb := rb5) (rb' := rb6)
    rfl rfl (evalPure_mov64 .x21 (by decide) rfl (by reg_proj [rb5, rb4, hx21_3, stackTop])))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x94: bl mt_spawn
  mt_apply (wpStop_m_bl (i := 37) (dest := 0x1010530#64) (retAddr := 0x10105f4#64 + 0x98#64)
    (rb := rb6) rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- Call mt_spawn(worker_fn, 0, stackTop)
  have hstkTop16 : stackTop.toNat % 16 = 0 := by
    have h1 : ∀ k : Nat, k < 4 → (0x1031480#64 + BitVec.ofNat 64 ((k + 1) * 8192)).toNat % 16 = 0 := by decide
    exact h1 w.val w.isLt
  have hstkTop_nz : stackTop ≠ 16#64 := by
    have h1 : ∀ k : Nat, k < 4 → (0x1031480#64 + BitVec.ofNat 64 ((k + 1) * 8192)) ≠ 16#64 := by decide
    exact h1 w.val w.isLt
  have hstk_base : stackTop - BitVec.ofNat 64 8192 =
      0x1031480#64 + BitVec.ofNat 64 (w.val * 8192) := by
    have h1 : ∀ k : Nat, k < 4 →
        (0x1031480#64 + BitVec.ofNat 64 ((k + 1) * 8192)) - BitVec.ofNat 64 8192 =
        0x1031480#64 + BitVec.ofNat 64 (k * 8192) := by decide
    exact h1 w.val w.isLt
  let rb6ret : MachineRegs := rb6.writeReg64 .x30 (0x10105f4#64 + 0x98#64)
  mt_apply (rt.spawn_spec_ret (stop := stop) (tid := mainTid) (E := ⊤)
    (fn := 0x1010578#64) (arg := 0#64) (stackTop := stackTop)
    (stackSize := 8192) (stackBytes := stkBs)
    (rb := rb6ret) (r := none)
    (dq := .discard) (tp := 0#64) (sas := {}) (sm := 0#64)
    (P_child := iprop(FanoutCtx rt γ γWg dataBytes len nchunks ∗
                      ptsToBytes 0x1020874#64 dqW dataBytes ∗
                      rt.WgWorkerTok γWg w.val ∗ ghostHalf (γ.workerGName w) 0))
    (F := iprop(codeWords (Extra := FanoutExtra) 0x10105f4#64 mainWords ∗
                rt.WgAdder γWg (w.val + 1) ∗
                (∀ rb' : MachineRegs,
                  ⌜rb'.sp = rb.sp ∧ rb'.x19 = rb.x19 ∧ rb'.x20 = 0x1020870#64 ∧
                   rb'.x21 = 0x1031480#64 + BitVec.ofNat 64 ((w.val + 2) * 8192) ∧
                   rb'.x22 = 0x1010578#64 ∧ rb'.x23 = BitVec.ofNat 64 (3 - w.val)⌝ -∗
                  multiThreaded -∗ regsOwnAt mainTid rb' -∗ exclMonAt mainTid none -∗
                  tpidrOwnAt mainTid .discard 0#64 -∗
                  ownMtFrag (atTid mainTid (fragSigAltStack {})) -∗
                  ownMtFrag (atTid mainTid (fragSigMask 0#64)) -∗
                  rt.WgAdder γWg (w.val + 1) -∗
                  wpStop Program.pureMem stop mainTid ⊤
                    (if w.val < 3 then 0x10105f4#64 + 0x7c#64 else 0x10105f4#64 + 0xa4#64))))
    hstkTop16 (by decide) (by decide) hstk
    (by reg_proj [rb6ret, rb6, rb5, rb4]) (by reg_proj [rb6ret, rb6, rb5]) (by reg_proj [rb6ret, rb6]) hstkTop_nz
    -- Parent continuation at +0x98..+0xa0
    (fun rb7 hpcr7 => by
      rw [show rb6ret.x30 = 0x10105f4#64 + 0x98#64 by reg_proj [rb6ret]]
      mt_start as ⟨#hMT, ⟨hR', ⟨hEx', ⟨hTp', ⟨hSas', ⟨hSm', ⟨#hEr', ⟨#hCode', ⟨hAdd'', hK'⟩⟩⟩⟩⟩⟩⟩⟩⟩
      have hsp7 : rb7.sp = rb.sp := by rw [hpcr7.2.2.2.2.2.2.2.2.2.2.2.2]; reg_proj [rb6ret, rb6, rb5, rb4, hsp3]
      have hx19_7 : rb7.x19 = rb.x19 := by rw [hpcr7.1]; reg_proj [rb6ret, rb6, rb5, rb4, hx19_3]
      have hx20_7 : rb7.x20 = 0x1020870#64 := by rw [hpcr7.2.1]; reg_proj [rb6ret, rb6, rb5, rb4, hx20_3]
      have hx21_7 : rb7.x21 = stackTop := by rw [hpcr7.2.2.1]; reg_proj [rb6ret, rb6, rb5, rb4, hx21_3, stackTop]
      have hx22_7 : rb7.x22 = 0x1010578#64 := by rw [hpcr7.2.2.2.1]; reg_proj [rb6ret, rb6, rb5, rb4, hx22_3]
      have hx23_7 : rb7.x23 = BitVec.ofNat 64 (4 - w.val) := by rw [hpcr7.2.2.2.2.1]; reg_proj [rb6ret, rb6, rb5, rb4, hx23_3]
      -- +0x98: subs x23, x23, #1
      have hsub1 : BitVec.ofNat 64 (4 - w.val) - (1#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 (3 - w.val) := by
        have h1 : ∀ k : Nat, k < 4 → BitVec.ofNat 64 (4 - k) - (1#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 (3 - k) := by decide
        exact h1 w.val w.isLt
      let rb8 : MachineRegs :=
        (rb7.writeReg64 .x23 (BitVec.ofNat 64 (3 - w.val))).setPState
          (AtomSep.subPState (BitVec.ofNat 64 (4 - w.val)) ((1#12 : BitVec 12).zeroExtend 64))
      mt_apply (wpStop_m_pure (i := 38) (pc' := 0x10105f4#64 + 0x9c#64) (rb := rb7) (rb' := rb8)
        rfl rfl (evalPure_subsImm64 .x23 1#12 (by decide) rfl (by reg_proj [hx23_7]) hsub1))
      mt_splitl []; · mt_exact hCode'
      mt_splitl []; · mt_exact hEr'
      mt_splitl [hR']; · mt_exact hR'
      mt_intro hR'
      -- +0x9c: add x21, x21, #0x2000
      let stackTop' : BitVec 64 := 0x1031480#64 + BitVec.ofNat 64 ((w.val + 2) * 8192)
      have hadd2000 : stackTop + (if true = true then (2#12 : BitVec 12).zeroExtend 64 <<< 12 else (2#12 : BitVec 12).zeroExtend 64) = stackTop' := by
        have h1 : ∀ k : Nat, k < 4 →
            (0x1031480#64 + BitVec.ofNat 64 ((k + 1) * 8192)) + ((2#12 : BitVec 12).zeroExtend 64 <<< 12) =
            0x1031480#64 + BitVec.ofNat 64 ((k + 2) * 8192) := by decide
        exact h1 w.val w.isLt
      let rb9 : MachineRegs := rb8.writeReg64 .x21 stackTop'
      mt_apply (wpStop_m_pure (i := 39) (pc' := 0x10105f4#64 + 0xa0#64) (rb := rb8) (rb' := rb9)
        rfl rfl (evalPure_addImm64 .x21 2#12 true (by decide) rfl (by reg_proj [rb8, hx21_7]) hadd2000))
      mt_splitl []; · mt_exact hCode'
      mt_splitl []; · mt_exact hEr'
      mt_splitl [hR']; · mt_exact hR'
      mt_intro hR'
      -- +0xa0: b.ne +0x7c
      have hne_pc : (if (BitVec.ofNat 64 (4 - w.val) != (1#12 : BitVec 12).zeroExtend 64) = true then
          0x10105f4#64 + 0xa0#64 + (-0x24#64) else 0x10105f4#64 + 0xa0#64 + 4#64) =
          (if w.val < 3 then 0x10105f4#64 + 0x7c#64 else 0x10105f4#64 + 0xa4#64) := by
        have h1 : ∀ k : Fin 4,
            (if (BitVec.ofNat 64 (4 - k.val) != (1#12 : BitVec 12).zeroExtend 64) = true then
              0x10105f4#64 + 0xa0#64 + (-0x24#64) else 0x10105f4#64 + 0xa0#64 + 4#64) =
            (if k.val < 3 then 0x10105f4#64 + 0x7c#64 else 0x10105f4#64 + 0xa4#64) := by decide
        exact h1 w
      mt_apply (wpStop_m_pure (i := 40)
        (pc' := if w.val < 3 then 0x10105f4#64 + 0x7c#64 else 0x10105f4#64 + 0xa4#64)
        (rb := rb9) (rb' := rb9) rfl rfl
        (evalPure_bCondNE (-0x24#64) (BitVec.ofNat 64 (4 - w.val) != (1#12 : BitVec 12).zeroExtend 64)
          (by decide) (by reg_proj [rb9, rb8]) rfl hne_pc))
      mt_splitl []; · mt_exact hCode'
      mt_splitl []; · mt_exact hEr'
      mt_splitl [hR']; · mt_exact hR'
      mt_intro hR'
      have hsp9 : rb9.sp = rb.sp := by reg_proj [rb9, rb8, hsp7]
      have hx19_9 : rb9.x19 = rb.x19 := by reg_proj [rb9, rb8, hx19_7]
      have hx20_9 : rb9.x20 = 0x1020870#64 := by reg_proj [rb9, rb8, hx20_7]
      have hx21_9 : rb9.x21 = stackTop' := by reg_proj [rb9]
      have hx22_9 : rb9.x22 = 0x1010578#64 := by reg_proj [rb9, rb8, hx22_7]
      have hx23_9 : rb9.x23 = BitVec.ofNat 64 (3 - w.val) := by reg_proj [rb9, rb8]
      mt_apply (intro_pure_hyp (Extra := FanoutExtra)
        (⟨hsp9, hx19_9, hx20_9, hx21_9, hx22_9, hx23_9⟩ :
          rb9.sp = rb.sp ∧ rb9.x19 = rb.x19 ∧ rb9.x20 = 0x1020870#64 ∧
          rb9.x21 = stackTop' ∧ rb9.x22 = 0x1010578#64 ∧ rb9.x23 = BitVec.ofNat 64 (3 - w.val)))
      mt_intro hP9
      mt_specialize hK' with %rb9 hP9 hMT hR' hEx' hTp' hSas' hSm' hAdd''
      mt_exact hK')
    -- Child thread body (`worker_fn_spec`)
    (fun childTid childRb stackBytes' _ _ hspC hx30C hlenC => by
      mt_start as ⟨#hRetC, ⟨⟨#hCtxC, ⟨hDataC, ⟨hWTokC, hWGC⟩⟩⟩, ⟨#hMtC, ⟨hStkC, ⟨hRC, ⟨hExC, ⟨_, ⟨_, ⟨_, #hErC⟩⟩⟩⟩⟩⟩⟩⟩⟩
      mt_apply (worker_fn_spec rt (stop := stop) (tid := childTid) (γ := γ) (γWg := γWg)
        (dataBytes := dataBytes) (len := len) (nchunks := nchunks) (dqW := dqW) (w := w)
        (stackTop := stackTop) (retPc := 0x1010530#64 + 60#64)
        hlen_le hdlen hnchunks hnchunks_len hstkTop16 hspC hx30C hlenC)
      mt_splitl []; · mt_exact hCtxC
      mt_splitl []; · mt_modintro; have hx30C' : childRb.x30 = 0x1010530#64 + 60#64 := hx30C; rw [← hx30C']; mt_exact hRetC
      mt_splitl [hRC]; · mt_exact hRC
      mt_splitl [hExC]; · mt_exact hExC
      mt_splitl [hStkC]; · mt_exact hStkC
      mt_splitl [hDataC]; · mt_exact hDataC
      mt_splitl [hWTokC]; · mt_exact hWTokC
      mt_exact hWGC))
  rw [hstk_base]
  mt_splitl []; · mt_exact hRT
  mt_splitl [hTh]; · mt_exact hTh
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hTp]; · mt_exact hTp
  mt_splitl [hSas]; · mt_exact hSas
  mt_splitl [hSm]; · mt_exact hSm
  mt_splitl []; · mt_exact hEr
  mt_splitl [hStk]; · mt_exact hStk
  mt_splitl [hData, hWTok, hWG]
  · mt_splitl []; · mt_exact hCtx
    mt_splitl [hData]; · mt_exact hData
    mt_splitl [hWTok]; · mt_exact hWTok
    mt_exact hWG
  mt_splitl []; · mt_exact hCode
  mt_splitl [hAdd']; · mt_exact hAdd'
  mt_exact hK

private theorem c_main_send_loop
    {stop : MtState → List Arm64.Effect → Prop}
    {γ : FanoutHandle} {γWg : rt.WgHandle}
    {dataBytes : List (BitVec 8)} {len nchunks : Nat} {sp1 : BitVec 64}
    (hlen_le : len ≤ 65536) (hnchunks : nchunks ≤ 64)
    (hnchunks_len : ∀ i, i < nchunks → i * 1024 < len)
    (hsp16 : sp1.toNat % 16 = 0) :
    ∀ (rem i : Nat) (_hrem : 1 ≤ rem) (_hsum : i + rem = nchunks)
      (rb : MachineRegs) (r : ExclRes) (stk64 : List (BitVec 8)),
      rb.sp = sp1 →
      rb.x19 = BitVec.ofNat 64 len →
      rb.x20 = BitVec.ofNat 64 i →
      rb.x21 = 0x1020874#64 + BitVec.ofNat 64 (i * 1024) →
      rb.x22 = 0x1020820#64 →
      rb.x23 = BitVec.ofNat 64 nchunks →
      rb.x24 = 0#64 - BitVec.ofNat 64 (i * 1024) →
      rb.x25 = BitVec.ofNat 64 ((i + 1) * 1024) →
      stk64.length = 64 →
      iprop(MainCtx rt γ γWg dataBytes len nchunks ∗
            regsOwnAt mainTid rb ∗ exclMonAt mainTid r ∗
            ptsToBytes (sp1 - 64#64) (.own 1) stk64 ∗
            ghostHalf γ.jSent i ∗ ghostHalf γ.jClosed 0 ∗
            bigSepFin rem (fun j => setElem γ.tok (i + j.val)) ∗
            (∀ (rb' : MachineRegs) (stk64' : List (BitVec 8)),
              ⌜rb'.sp = sp1 ∧ rb'.x19 = BitVec.ofNat 64 len ∧
               rb'.x23 = BitVec.ofNat 64 nchunks ∧ stk64'.length = 64⌝ -∗
              regsOwnAt mainTid rb' -∗ exclMonAt mainTid none -∗
              ptsToBytes (sp1 - 64#64) (.own 1) stk64' -∗
              ghostHalf γ.jSent nchunks -∗ ghostHalf γ.jClosed 0 -∗
              wpStop Program.pureMem stop mainTid ⊤ (0x10105f4#64 + 0x100#64))) ⊢
        wpStop Program.pureMem stop mainTid ⊤ (0x10105f4#64 + 0xcc#64) := by
  have hCtxU : MainCtx rt γ γWg dataBytes len nchunks ⊢
      iprop(codeWords (Extra := FanoutExtra) 0x10105f4#64 mainWords ∗
            rt.RuntimeCode ∗
            rt.Chan N_jobs_mu N_jobs_seq 0x1020820#64 0x1030878#64 64 (jobsGhost γ 0x1020874#64 len nchunks) ∗
            erasedTrace) := by
    unfold MainCtx; rw [fanoutCtx_eq]
    mt_start as ⟨#hM, ⟨#u1, ⟨#hRT, ⟨#hJobs, ⟨#u2, ⟨#u3, ⟨#u4, #hEr⟩⟩⟩⟩⟩⟩⟩
    mt_splitl []; · mt_exact hM
    mt_splitl []; · mt_exact hRT
    mt_splitl []; · mt_exact hJobs
    mt_exact hEr
  intro rem
  induction rem with
  | zero => intro _ h; omega
  | succ rem' ih =>
    intro i _ hsum rb r stk64 hsp hx19 hx20 hx21 hx22 hx23 hx24 hx25 hstk64
    mt_start as ⟨#hMCtx, ⟨hR, ⟨hEx, ⟨hStk, ⟨hSent, ⟨hCl, ⟨hToks, hK⟩⟩⟩⟩⟩⟩⟩
    mt_apply (entails_cut hCtxU); mt_splitl []; · mt_exact hMCtx
    mt_intro ⟨#hCode, ⟨#hRT, ⟨#hJobs, #hEr⟩⟩⟩
    -- Peel head token `setElem γ.tok i`
    mt_apply (entails_cut (A := bigSepFin (rem' + 1) (fun j => setElem (Extra := FanoutExtra) γ.tok (i + j.val)))
      (B := iprop(setElem γ.tok i ∗ bigSepFin rem' (fun j => setElem γ.tok ((i + 1) + j.val))))
      (by have heq : bigSepFin (rem' + 1) (fun j => setElem (Extra := FanoutExtra) γ.tok (i + j.val)) =
              iprop(setElem γ.tok i ∗ bigSepFin rem' (fun j => setElem γ.tok ((i + 1) + j.val))) := by
            rw [bigSepFin_succ]; simp only [Fin.val_zero, Nat.add_zero]
            congr 1; congr 1; funext j; simp only [Fin.val_succ, show i + (j.val + 1) = (i + 1) + j.val by omega]
          rw [heq]))
    mt_splitl [hToks]; · mt_exact hToks
    mt_intro ⟨hTok, hToksRest⟩
    -- +0xcc: cmp x19, x25
    let rb1 : MachineRegs :=
      rb.setPState (AtomSep.subPState (BitVec.ofNat 64 len) (BitVec.ofNat 64 ((i + 1) * 1024)))
    mt_apply (wpStop_m_pure (i := 51) (pc' := 0x10105f4#64 + 0xd0#64) (rb := rb) (rb' := rb1)
      rfl rfl (evalPure_cmp64 .x19 .x25 (by decide) rfl (by reg_proj [hx19]) (by reg_proj [hx25])))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- +0xd0: mov x0, x22
    let rb2 : MachineRegs := rb1.writeReg64 .x0 0x1020820#64
    mt_apply (wpStop_m_pure (i := 52) (pc' := 0x10105f4#64 + 0xd4#64) (rb := rb1) (rb' := rb2)
      rfl rfl (evalPure_mov64 .x22 (by decide) rfl (by reg_proj [rb1, hx22])))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- +0xd4: mov x1, x20
    let rb3 : MachineRegs := rb2.writeReg64 .x1 (BitVec.ofNat 64 i)
    mt_apply (wpStop_m_pure (i := 53) (pc' := 0x10105f4#64 + 0xd8#64) (rb := rb2) (rb' := rb3)
      rfl rfl (evalPure_mov64 .x20 (by decide) rfl (by reg_proj [rb2, rb1, hx20])))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- +0xd8: csel x8, x19, x25, lo
    let endBv : BitVec 64 :=
      if (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 ((i + 1) * 1024)) then
        BitVec.ofNat 64 len else BitVec.ofNat 64 ((i + 1) * 1024)
    let rb4 : MachineRegs := rb3.writeReg64 .x8 endBv
    mt_apply (wpStop_m_pure (i := 54) (pc' := 0x10105f4#64 + 0xdc#64) (rb := rb3) (rb' := rb4)
      rfl rfl (evalPure_csel64_CC .x19 .x25 (by decide) rfl
        (by reg_proj [rb3, rb2, rb1]) (by reg_proj [rb3, rb2, rb1, hx19]) (by reg_proj [rb3, rb2, rb1, hx25])))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- +0xdc: mov x2, x21
    let rb5 : MachineRegs := rb4.writeReg64 .x2 (0x1020874#64 + BitVec.ofNat 64 (i * 1024))
    mt_apply (wpStop_m_pure (i := 55) (pc' := 0x10105f4#64 + 0xe0#64) (rb := rb4) (rb' := rb5)
      rfl rfl (evalPure_mov64 .x21 (by decide) rfl (by reg_proj [rb4, rb3, rb2, rb1, hx21])))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- +0xe0: add x3, x8, x24
    have hclBv : endBv + (0#64 - BitVec.ofNat 64 (i * 1024)) = BitVec.ofNat 64 (chunkLen len i) :=
      bv_csel_chunkLen len i hlen_le (by omega) (hnchunks_len i (by omega))
    let rb6 : MachineRegs := rb5.writeReg64 .x3 (BitVec.ofNat 64 (chunkLen len i))
    mt_apply (wpStop_m_pure (i := 56) (pc' := 0x10105f4#64 + 0xe4#64) (rb := rb5) (rb' := rb6)
      rfl rfl (evalPure_addReg64 .x8 .x24 (by decide) rfl
        (by reg_proj [rb5, rb4]) (by reg_proj [rb5, rb4, rb3, rb2, rb1, hx24]) hclBv))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- +0xe4: bl mt_chan_send
    mt_apply (wpStop_m_bl (i := 57) (dest := 0x101033c#64) (retAddr := 0x10105f4#64 + 0xe8#64)
      (rb := rb6) rfl rfl (by decide) rfl rfl)
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    let jobMsg : MtMsg :=
      (BitVec.ofNat 64 i, 0x1020874#64 + BitVec.ofNat 64 (i * 1024), BitVec.ofNat 64 (chunkLen len i))
    let rbSend : MachineRegs := rb6.writeReg64 .x30 (0x10105f4#64 + 0xe8#64)
    have hspSend : rbSend.sp = sp1 := by reg_proj [rbSend, rb6, rb5, rb4, rb3, rb2, rb1, hsp]
    mt_apply (rt.chan_send_spec (N_mu := N_jobs_mu) (N_seq := N_jobs_seq) (E := ⊤)
      (pc := 0x101033c#64) (ch := 0x1020820#64) (buf := 0x1030878#64) (cap := 64)
      (msg := jobMsg) (UserGhost := jobsGhost γ 0x1020874#64 len nchunks)
      (P_in := iprop(ghostHalf γ.jSent i ∗ ghostHalf γ.jClosed 0 ∗ setElem γ.tok i))
      (P_out := iprop(ghostHalf γ.jSent (i + 1) ∗ ghostHalf γ.jClosed 0))
      (F := iprop(bigSepFin rem' (fun j => setElem γ.tok ((i + 1) + j.val))))
      (rb := rbSend) (r := r) (stkBs := stk64)
      rfl (Namespace.sub_top _) (Namespace.sub_top _)
      (by rw [hspSend]; exact hsp16)
      (by reg_proj [rbSend, rb6, rb5, rb4, rb3, rb2])
      (by reg_proj [rbSend, rb6, rb5, rb4, rb3, jobMsg])
      (by reg_proj [rbSend, rb6, rb5, jobMsg])
      (by reg_proj [rbSend, rb6, jobMsg]) hstk64
      (fun q cl _ => jobs_send_shift (by omega) hnchunks q cl))
    rw [hspSend]
    mt_splitl []; · mt_exact hRT
    mt_splitl []; · mt_exact hJobs
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hStk]; · mt_exact hStk
    mt_splitl [hSent, hCl, hTok]
    · mt_splitl [hSent]; · mt_exact hSent
      mt_splitl [hCl]; · mt_exact hCl
      mt_exact hTok
    mt_splitl [hToksRest]; · mt_exact hToksRest
    mt_intro %rb7 %hpcr7 %stk64' %hstk64' hR hEx hStk ⟨hSent', hCl'⟩ hToksRest
    rw [show rbSend.x30 = 0x10105f4#64 + 0xe8#64 by reg_proj [rbSend]]
    have hsp7 : rb7.sp = sp1 := by rw [hpcr7.2.2.2.2.2.2.2.2.2.2.2.2]; exact hspSend
    have hx19_7 : rb7.x19 = BitVec.ofNat 64 len := by rw [hpcr7.1]; reg_proj [rbSend, rb6, rb5, rb4, rb3, rb2, rb1, hx19]
    have hx20_7 : rb7.x20 = BitVec.ofNat 64 i := by rw [hpcr7.2.1]; reg_proj [rbSend, rb6, rb5, rb4, rb3, rb2, rb1, hx20]
    have hx21_7 : rb7.x21 = 0x1020874#64 + BitVec.ofNat 64 (i * 1024) := by rw [hpcr7.2.2.1]; reg_proj [rbSend, rb6, rb5, rb4, rb3, rb2, rb1, hx21]
    have hx22_7 : rb7.x22 = 0x1020820#64 := by rw [hpcr7.2.2.2.1]; reg_proj [rbSend, rb6, rb5, rb4, rb3, rb2, rb1, hx22]
    have hx23_7 : rb7.x23 = BitVec.ofNat 64 nchunks := by rw [hpcr7.2.2.2.2.1]; reg_proj [rbSend, rb6, rb5, rb4, rb3, rb2, rb1, hx23]
    have hx24_7 : rb7.x24 = 0#64 - BitVec.ofNat 64 (i * 1024) := by rw [hpcr7.2.2.2.2.2.1]; reg_proj [rbSend, rb6, rb5, rb4, rb3, rb2, rb1, hx24]
    have hx25_7 : rb7.x25 = BitVec.ofNat 64 ((i + 1) * 1024) := by rw [hpcr7.2.2.2.2.2.2.1]; reg_proj [rbSend, rb6, rb5, rb4, rb3, rb2, rb1, hx25]
    -- +0xe8: add x20, x20, #1
    let rb8 : MachineRegs := rb7.writeReg64 .x20 (BitVec.ofNat 64 (i + 1))
    mt_apply (wpStop_m_pure (i := 58) (pc' := 0x10105f4#64 + 0xec#64) (rb := rb7) (rb' := rb8)
      rfl rfl (evalPure_addImm64 .x20 1#12 false (a := BitVec.ofNat 64 i) (by decide) rfl
        (by reg_proj [hx20_7])
        (by change BitVec.ofNat 64 i + BitVec.ofNat 64 1 = BitVec.ofNat 64 (i + 1)
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat])))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- +0xec: add x25, x25, #0x400
    let rb9 : MachineRegs := rb8.writeReg64 .x25 (BitVec.ofNat 64 ((i + 2) * 1024))
    mt_apply (wpStop_m_pure (i := 59) (pc' := 0x10105f4#64 + 0xf0#64) (rb := rb8) (rb' := rb9)
      rfl rfl (evalPure_addImm64 .x25 0x400#12 false (a := BitVec.ofNat 64 ((i + 1) * 1024)) (by decide) rfl
        (by reg_proj [rb8, hx25_7])
        (by change BitVec.ofNat 64 ((i + 1) * 1024) + BitVec.ofNat 64 1024 = BitVec.ofNat 64 ((i + 2) * 1024)
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- +0xf0: sub x24, x24, #0x400
    let rb10 : MachineRegs := rb9.writeReg64 .x24 (0#64 - BitVec.ofNat 64 ((i + 1) * 1024))
    mt_apply (wpStop_m_pure (i := 60) (pc' := 0x10105f4#64 + 0xf4#64) (rb := rb9) (rb' := rb10)
      rfl rfl (evalPure_subImm64 .x24 0x400#12 (a := 0#64 - BitVec.ofNat 64 (i * 1024)) (by decide) rfl
        (by reg_proj [rb9, rb8, hx24_7])
        (by change (0#64 - BitVec.ofNat 64 (i * 1024)) - BitVec.ofNat 64 1024 = 0#64 - BitVec.ofNat 64 ((i + 1) * 1024)
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- +0xf4: cmp x23, x20
    let rb11 : MachineRegs :=
      rb10.setPState (AtomSep.subPState (BitVec.ofNat 64 nchunks) (BitVec.ofNat 64 (i + 1)))
    mt_apply (wpStop_m_pure (i := 61) (pc' := 0x10105f4#64 + 0xf8#64) (rb := rb10) (rb' := rb11)
      rfl rfl (evalPure_cmp64 .x23 .x20 (by decide) rfl
        (by reg_proj [rb10, rb9, rb8, hx23_7]) (by reg_proj [rb10, rb9, rb8])))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- +0xf8: add x21, x21, #0x400
    let rb12 : MachineRegs := rb11.writeReg64 .x21 (0x1020874#64 + BitVec.ofNat 64 ((i + 1) * 1024))
    mt_apply (wpStop_m_pure (i := 62) (pc' := 0x10105f4#64 + 0xfc#64) (rb := rb11) (rb' := rb12)
      rfl rfl (evalPure_addImm64 .x21 0x400#12 false (a := 0x1020874#64 + BitVec.ofNat 64 (i * 1024)) (by decide) rfl
        (by reg_proj [rb11, rb10, rb9, rb8, hx21_7])
        (by change (0x1020874#64 + BitVec.ofNat 64 (i * 1024)) + BitVec.ofNat 64 1024 = 0x1020874#64 + BitVec.ofNat 64 ((i + 1) * 1024)
            exact bv_add_chunk1024 0x1020874#64 i)))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    have hsp12 : rb12.sp = sp1 := by reg_proj [rb12, rb11, rb10, rb9, rb8, hsp7]
    have hx19_12 : rb12.x19 = BitVec.ofNat 64 len := by reg_proj [rb12, rb11, rb10, rb9, rb8, hx19_7]
    have hx20_12 : rb12.x20 = BitVec.ofNat 64 (i + 1) := by reg_proj [rb12, rb11, rb10, rb9, rb8]
    have hx21_12 : rb12.x21 = 0x1020874#64 + BitVec.ofNat 64 ((i + 1) * 1024) := by reg_proj [rb12]
    have hx22_12 : rb12.x22 = 0x1020820#64 := by reg_proj [rb12, rb11, rb10, rb9, rb8, hx22_7]
    have hx23_12 : rb12.x23 = BitVec.ofNat 64 nchunks := by reg_proj [rb12, rb11, rb10, rb9, rb8, hx23_7]
    have hx24_12 : rb12.x24 = 0#64 - BitVec.ofNat 64 ((i + 1) * 1024) := by reg_proj [rb12, rb11, rb10]
    have hx25_12 : rb12.x25 = BitVec.ofNat 64 ((i + 2) * 1024) := by reg_proj [rb12, rb11, rb10, rb9]
    -- +0xfc: b.ne +0xcc
    cases rem' with
    | zero =>
      have hi_eq : i + 1 = nchunks := by omega
      mt_apply (wpStop_m_pure (i := 63) (pc' := 0x10105f4#64 + 0x100#64) (rb := rb12) (rb' := rb12)
        rfl rfl (ev_bne_m30 false
          (a := BitVec.ofNat 64 nchunks) (b := BitVec.ofNat 64 (i + 1))
          (by reg_proj [rb12, rb11])
          (by rw [hi_eq]; exact bne_self_eq_false _) rfl))
      mt_splitl []; · mt_exact hCode
      mt_splitl []; · mt_exact hEr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      mt_apply (entails_cut (A := ghostHalf (Extra := FanoutExtra) γ.jSent (i + 1))
        (B := ghostHalf γ.jSent nchunks) (by rw [hi_eq]))
      mt_splitl [hSent']; · mt_exact hSent'
      mt_intro hSentN
      mt_apply (intro_pure_hyp (Extra := FanoutExtra)
        (⟨hsp12, hx19_12, hx23_12, hstk64'⟩ :
          rb12.sp = sp1 ∧ rb12.x19 = BitVec.ofNat 64 len ∧
          rb12.x23 = BitVec.ofNat 64 nchunks ∧ stk64'.length = 64))
      mt_intro hP12
      mt_specialize hK with %rb12 %stk64' hP12 hR hEx hStk hSentN hCl'
      mt_exact hK
    | succ rem'' =>
      have hne_bv : (BitVec.ofNat 64 nchunks != BitVec.ofNat 64 (i + 1)) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro hsub
        have := congrArg BitVec.toNat hsub
        simp only [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : nchunks < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)] at this
        omega
      mt_apply (wpStop_m_pure (i := 63) (pc' := 0x10105f4#64 + 0xcc#64) (rb := rb12) (rb' := rb12)
        rfl rfl (ev_bne_m30 true (by reg_proj [rb12, rb11]) hne_bv rfl))
      mt_splitl []; · mt_exact hCode
      mt_splitl []; · mt_exact hEr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      mt_apply (ih (i + 1) (by omega) (by omega) rb12 none stk64'
        hsp12 hx19_12 hx20_12 hx21_12 hx22_12 hx23_12 hx24_12 hx25_12 hstk64')
      mt_splitl []; · mt_exact hMCtx
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hEx]; · mt_exact hEx
      mt_splitl [hStk]; · mt_exact hStk
      mt_splitl [hSent']; · mt_exact hSent'
      mt_splitl [hCl']; · mt_exact hCl'
      mt_splitl [hToksRest]; · mt_exact hToksRest
      mt_exact hK

private theorem c_main_recv_loop
    {stop : MtState → List Arm64.Effect → Prop}
    {γ : FanoutHandle} {γWg : rt.WgHandle}
    {dataBytes : List (BitVec 8)} {len nchunks : Nat} {sp1 : BitVec 64}
    (hnchunks : nchunks ≤ 64) (hsp16 : sp1.toNat % 16 = 0) :
    iprop(MainCtx rt γ γWg dataBytes len nchunks ∗
          (∀ (rb' : MachineRegs) (seen' : List (BitVec 8)) (got' : List (BitVec 32)),
            ⌜rb'.sp = sp1 ∧ rb'.x19 = BitVec.ofNat 64 len ∧
             rb'.x21 = BitVec.ofNat 64 nchunks ∧ rb'.x23 = BitVec.ofNat 64 nchunks ∧
             seen'.length = 64 ∧ got'.length = 64 ∧ countNonZero seen' nchunks = nchunks⌝ -∗
            regsOwnAt mainTid rb' -∗
            ptsToBytes 0x1039480#64 (.own 1) seen' -∗
            ptsToU32s 0x10394c0#64 (.own 1) got' -∗
            seenResInv γ.tok dataBytes len nchunks seen' got' -∗
            wpStop Program.pureMem stop mainTid ⊤ (0x10105f4#64 + 0x18c#64))) ⊢
      iprop(∀ (count : Nat) (rb : MachineRegs) (r : ExclRes)
              (m : MtMsg) (stk32 : List (BitVec 8))
              (seen : List (BitVec 8)) (got : List (BitVec 32)),
        ⌜rb.sp = sp1 ∧ rb.x19 = BitVec.ofNat 64 len ∧ rb.x20 = 0x1020848#64 ∧
         rb.x21 = BitVec.ofNat 64 count ∧ rb.x22 = 0x1039480#64 ∧
         rb.x23 = BitVec.ofNat 64 nchunks ∧ rb.x24 = 0x10394c0#64 ∧ rb.x25 = 1#64 ∧
         stk32.length = 32 ∧ seen.length = 64 ∧ got.length = 64 ∧
         countNonZero seen nchunks = count ∧ ValidRes dataBytes len nchunks m⌝ -∗
        regsOwnAt mainTid rb -∗ exclMonAt mainTid r -∗
        ptsToBytes (sp1 - 32#64) (.own 1) stk32 -∗
        ptsToMsg (sp1 + 8#64) (.own 1) m -∗
        setElem γ.tok m.1.toNat -∗
        ptsToBytes 0x1039480#64 (.own 1) seen -∗
        ptsToU32s 0x10394c0#64 (.own 1) got -∗
        seenResInv γ.tok dataBytes len nchunks seen got -∗
        ghostHalf γ.rPop (count + 1) -∗
        ghostHalf γ.w0 0 -∗ ghostHalf γ.w1 0 -∗ ghostHalf γ.w2 0 -∗ ghostHalf γ.w3 0 -∗
        monoNatLb γ.jPop nchunks -∗
        wpStop Program.pureMem stop mainTid ⊤ (0x10105f4#64 + 0x158#64)) := by
  have hCtxU : MainCtx rt γ γWg dataBytes len nchunks ⊢
      iprop(codeWords (Extra := FanoutExtra) 0x10105f4#64 mainWords ∗
            rt.RuntimeCode ∗
            rt.Chan N_res_mu N_res_seq 0x1020848#64 0x1030e78#64 64 (resGhost γ dataBytes len nchunks) ∗
            AcctInv N_acct γ nchunks ∗
            erasedTrace) := by
    unfold MainCtx; rw [fanoutCtx_eq]
    mt_start as ⟨#hM, ⟨#u1, ⟨#hRT, ⟨#u2, ⟨#hRes, ⟨#u3, ⟨#hAcct, #hEr⟩⟩⟩⟩⟩⟩⟩
    mt_splitl []; · mt_exact hM
    mt_splitl []; · mt_exact hRT
    mt_splitl []; · mt_exact hRes
    mt_splitl []; · mt_exact hAcct
    mt_exact hEr
  mt_start as ⟨#hMCtx, hExit⟩
  mt_apply (entails_cut hCtxU); mt_splitl []; · mt_exact hMCtx
  mt_intro ⟨#hCode, ⟨#hRT, ⟨#hRes, ⟨#hAcct, #hEr⟩⟩⟩⟩
  mt_loeb as hIH
  mt_intro %count %rb %r %m %stk32 %seen %got %hinv hR hEx hStk hMsg hTok hSeen hGot hSeenInv hRPo hW0 hW1 hW2 hW3 #hLb
  obtain ⟨hsp, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hstk32, hseenLen, hgotLen, hcnt, hVal⟩ := hinv
  obtain ⟨idx, hidx, hm1, hm2⟩ := hVal
  -- Unpack ptsToMsg (sp1 + 8) m
  have hMsgEq : ptsToMsg (Extra := FanoutExtra) (sp1 + 8#64) (.own 1) m =
      iprop(ptsTo64 (sp1 + 8#64) (.own 1) m.1 ∗ ptsTo64 (sp1 + 16#64) (.own 1) m.2.1 ∗
            ptsTo64 (sp1 + 24#64) (.own 1) m.2.2) := by
    rw [ptsToMsg_def, add_off_eq sp1 8#64 8#64 16#64 rfl, add_off_eq sp1 8#64 16#64 24#64 rfl]
  mt_apply (entails_cut (A := ptsToMsg (Extra := FanoutExtra) (sp1 + 8#64) (.own 1) m)
    (B := iprop(ptsTo64 (sp1 + 8#64) (.own 1) m.1 ∗ ptsTo64 (sp1 + 16#64) (.own 1) m.2.1 ∗
                ptsTo64 (sp1 + 24#64) (.own 1) m.2.2)) (by rw [hMsgEq]))
  mt_splitl [hMsg]; · mt_exact hMsg
  mt_intro ⟨hM0, ⟨hM1, hM2⟩⟩
  -- +0x158: ldr x8, [sp, #0x8]
  mt_apply (wpStop_m_ldr64_sp (i := 86) (pc' := 0x10105f4#64 + 0x15c#64)
    (sp1 := sp1) (off := 8#64) (rt := .x8) (v := m.1) rfl rfl rfl (by decide) hsp16 hsp)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM0]; · mt_exact hM0
  mt_intro ⟨hR, hM0⟩
  -- +0x15c: cmp x8, x23
  have hnotle : ¬ ((BitVec.ofNat 64 nchunks).toNat ≤ (BitVec.ofNat 64 idx).toNat) := by
    simp only [BitVec.toNat_ofNat]; omega
  let rb0 : MachineRegs := rb.writeReg64 .x8 m.1
  let rb1 : MachineRegs :=
    rb0.setPState (AtomSep.subPState (BitVec.ofNat 64 idx) (BitVec.ofNat 64 nchunks))
  mt_apply (wpStop_m_pure (i := 87) (pc' := 0x10105f4#64 + 0x160#64) (rb := rb0) (rb' := rb1)
    rfl rfl (evalPure_cmp64 .x8 .x23 (by decide) rfl (by reg_proj [rb0, hm1]) (by reg_proj [rb0, hx23])))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x160: b.hs +0x200 (not taken)
  mt_apply (wpStop_m_pure (i := 88) (pc' := 0x10105f4#64 + 0x164#64) (rb := rb1) (rb' := rb1)
    rfl rfl (evalPure_bCondCS_false 0xa0#64 (by decide) (by reg_proj [rb1]) hnotle rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- Apply `seenResInv_insert` to learn `seen[idx] = 0#8`
  let crcVal : BitVec 32 := crc32Update 0#32 (chunkSlice dataBytes len idx)
  have hm1_toNat : m.1.toNat = idx := by
    rw [hm1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  mt_apply (entails_cut (A := setElem (Extra := FanoutExtra) γ.tok m.1.toNat)
    (B := setElem γ.tok idx) (by rw [hm1_toNat]))
  mt_splitl [hTok]; · mt_exact hTok
  mt_intro hTokIdx
  mt_apply (entails_cut (seenResInv_insert γ.tok dataBytes len nchunks idx seen got
    hidx hseenLen hgotLen hnchunks))
  mt_splitl [hSeenInv, hTokIdx]
  · mt_splitl [hSeenInv]; · mt_exact hSeenInv
    mt_exact hTokIdx
  mt_intro ⟨%hseen_idx, hSeenInv'⟩
  -- Focus seen[idx]
  mt_apply (entails_cut (ptsToBytes_focus_byte (Extra := FanoutExtra) 0x1039480#64 seen idx
    (by omega) (by omega)))
  mt_splitl [hSeen]; · mt_exact hSeen
  mt_intro ⟨hSeenCell, hRestoreSeen⟩
  -- +0x164: ldrb w9, [x22, x8]
  mt_apply (wpStop_m_ldrb_regOff (i := 89) (pc' := 0x10105f4#64 + 0x168#64)
    (ea := 0x1039480#64 + BitVec.ofNat 64 idx) (b := seen[idx]'(by omega))
    (rn := .x22) (rm := .x8) (rt := .x9) (rb := rb1)
    rfl rfl rfl (by decide) (by decide)
    (by reg_proj [rb1, rb0, hx22, hm1]))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hSeenCell]; · mt_exact hSeenCell
  mt_intro ⟨hR, hSeenCell⟩
  -- +0x168: cbnz w9, +0x200 (not taken since seen[idx] = 0#8)
  let rb2 : MachineRegs := rb1.writeReg64 .x9 ((seen[idx]'(by omega)).zeroExtend 64)
  mt_apply (wpStop_m_pure (i := 90) (pc' := 0x10105f4#64 + 0x16c#64) (rb := rb2) (rb' := rb2)
    rfl rfl (evalPure_cbz32 0x98#64 true .x9 0#64 (by decide)
      (by reg_proj [rb2, hseen_idx]; rfl) rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x16c: ldr x9, [sp, #0x10]
  have hsp2 : rb2.sp = sp1 := by reg_proj [rb2, rb1, rb0, hsp]
  mt_apply (wpStop_m_ldr64_sp (i := 91) (pc' := 0x10105f4#64 + 0x170#64)
    (sp1 := sp1) (off := 0x10#64) (rt := .x9) (v := m.2.1) rfl rfl rfl (by decide) hsp16 hsp2)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM1]; · mt_exact hM1
  mt_intro ⟨hR, hM1⟩
  -- Repack ptsToMsg (sp1 + 8) m
  mt_apply (entails_cut (A := iprop(ptsTo64 (Extra := FanoutExtra) (sp1 + 8#64) (.own 1) m.1 ∗
      ptsTo64 (sp1 + 16#64) (.own 1) m.2.1 ∗ ptsTo64 (sp1 + 24#64) (.own 1) m.2.2))
    (B := ptsToMsg (sp1 + 8#64) (.own 1) m) (by rw [hMsgEq]))
  mt_splitl [hM0, hM1, hM2]
  · mt_splitl [hM0]; · mt_exact hM0
    mt_splitl [hM1]; · mt_exact hM1
    mt_exact hM2
  mt_intro hMsg
  -- +0x170: add x1, sp, #8
  let rb2' : MachineRegs := rb2.writeReg64 .x9 m.2.1
  let rb3 : MachineRegs := rb2'.writeReg64 .x1 (sp1 + 8#64)
  mt_apply (wpStop_m_pure (i := 92) (pc' := 0x10105f4#64 + 0x174#64) (rb := rb2') (rb' := rb3)
    rfl rfl (ev_add_x1_sp8 rfl (by reg_proj [rb2', hsp2]) rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x174: mov x0, x20
  let rb4 : MachineRegs := rb3.writeReg64 .x0 0x1020848#64
  mt_apply (wpStop_m_pure (i := 93) (pc' := 0x10105f4#64 + 0x178#64) (rb := rb3) (rb' := rb4)
    rfl rfl (ev_mov_x0_x20 rfl (by reg_proj [rb3, rb2', rb2, rb1, rb0, hx20])))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x178: strb w25, [x22, x8]
  mt_apply (wpStop_m_strb_regOff (i := 94) (pc' := 0x10105f4#64 + 0x17c#64)
    (ea := 0x1039480#64 + BitVec.ofNat 64 idx) (old := seen[idx]'(by omega)) (val := 1#8)
    (rn := .x22) (rm := .x8) (rt := .x25) (rb := rb4) (r := r)
    rfl rfl rfl (by decide) (by decide)
    (by reg_proj [rb4, rb3, rb2', rb2, rb1, rb0, hx22, hm1])
    (by reg_proj [rb4, rb3, rb2', rb2, rb1, rb0, hx25]; rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hSeenCell]; · mt_exact hSeenCell
  mt_intro ⟨hR, ⟨hEx, hSeenCell⟩⟩
  mt_specialize hRestoreSeen with %1#8 hSeenCell
  -- +0x17c: add x21, x21, #1
  let rb5 : MachineRegs := rb4.writeReg64 .x21 (BitVec.ofNat 64 (count + 1))
  mt_apply (wpStop_m_pure (i := 95) (pc' := 0x10105f4#64 + 0x180#64) (rb := rb4) (rb' := rb5)
    rfl rfl (evalPure_addImm64 .x21 1#12 false (a := BitVec.ofNat 64 count) (by decide) rfl
      (by reg_proj [rb4, rb3, rb2', rb2, rb1, rb0, hx21])
      (by change BitVec.ofNat 64 count + BitVec.ofNat 64 1 = BitVec.ofNat 64 (count + 1)
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat])))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- Focus got[idx]
  mt_apply (entails_cut (ptsToU32s_focus_elem (Extra := FanoutExtra) 0x10394c0#64 got idx
    (by omega) (by omega)))
  mt_splitl [hGot]; · mt_exact hGot
  mt_intro ⟨hGotCell, hRestoreGot⟩
  -- +0x180: str w9, [x24, x8, lsl #2]
  mt_apply (wpStop_m_str32_regOff (i := 96) (pc' := 0x10105f4#64 + 0x184#64)
    (ea := 0x10394c0#64 + (BitVec.ofNat 64 idx <<< 2)) (old := got[idx]'(by omega)) (val := crcVal)
    (rn := .x24) (rm := .x8) (rt := .x9) (rb := rb5) (r := none)
    rfl rfl rfl (by decide) (by decide)
    (by reg_proj [rb5, rb4, rb3, rb2', rb2, rb1, rb0, hx24, hm1])
    (by reg_proj [rb5, rb4, rb3, rb2', hm2, crcVal]; bv_omega))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hGotCell]; · mt_exact hGotCell
  mt_intro ⟨hR, ⟨hEx, hGotCell⟩⟩
  mt_specialize hRestoreGot with %crcVal hGotCell
  -- +0x184: bl mt_chan_recv
  mt_apply (wpStop_m_bl (i := 97) (dest := 0x1010410#64) (retAddr := 0x10105f4#64 + 0x188#64)
    (rb := rb5) rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- Call mt_chan_recv(&g_results, sp1 + 8)
  let rb5ret : MachineRegs := rb5.writeReg64 .x30 (0x10105f4#64 + 0x188#64)
  have hsp5ret : rb5ret.sp = sp1 := by reg_proj [rb5ret, rb5, rb4, rb3, rb2', hsp2]
  mt_apply (rt.chan_recv_spec (N_mu := N_res_mu) (N_seq := N_res_seq) (E := ⊤)
    (pc := 0x1010410#64) (ch := 0x1020848#64) (buf := 0x1030e78#64) (out := sp1 + 8#64) (cap := 64)
    (oldOut := m) (UserGhost := resGhost γ dataBytes len nchunks)
    (P_in := iprop(AcctInv N_acct γ nchunks ∗ ghostHalf γ.rPop (count + 1) ∗
                   ghostHalf γ.w0 0 ∗ ghostHalf γ.w1 0 ∗ ghostHalf γ.w2 0 ∗ ghostHalf γ.w3 0 ∗
                   monoNatLb γ.jPop nchunks))
    (Q_some := fun m' => iprop(ghostHalf γ.rPop (count + 2) ∗
                               ghostHalf γ.w0 0 ∗ ghostHalf γ.w1 0 ∗ ghostHalf γ.w2 0 ∗ ghostHalf γ.w3 0 ∗
                               setElem γ.tok m'.1.toNat ∗ ⌜ValidRes dataBytes len nchunks m'⌝))
    (Q_none := iprop(⌜count + 1 = nchunks⌝))
    (F := iprop(ptsToBytes 0x1039480#64 (.own 1) (seen.set idx 1#8) ∗
                ptsToU32s 0x10394c0#64 (.own 1) (got.set idx crcVal) ∗
                seenResInv γ.tok dataBytes len nchunks (seen.set idx 1#8) (got.set idx crcVal)))
    (rb := rb5ret) (r := none) (stkBs := stk32)
    rfl (Namespace.sub_top _) (Namespace.sub_top _)
    (by rw [hsp5ret]; exact hsp16)
    (by reg_proj [rb5ret, rb5, rb4]) (by reg_proj [rb5ret, rb5, rb4, rb3]) hstk32
    (fun m' q' cl => res_recv_some_shift m' q' cl)
    (res_recv_closed_shift (Namespace.sub_top _)))
  rw [hsp5ret]
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hRes
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hStk]; · mt_exact hStk
  mt_splitl [hMsg]; · mt_exact hMsg
  mt_splitl [hRPo, hW0, hW1, hW2, hW3]
  · mt_splitl []; · mt_exact hAcct
    mt_splitl [hRPo]; · mt_exact hRPo
    mt_splitl [hW0]; · mt_exact hW0
    mt_splitl [hW1]; · mt_exact hW1
    mt_splitl [hW2]; · mt_exact hW2
    mt_splitl [hW3]; · mt_exact hW3
    mt_exact hLb
  mt_splitl [hRestoreSeen, hRestoreGot, hSeenInv']
  · mt_splitl [hRestoreSeen]; · mt_exact hRestoreSeen
    mt_splitl [hRestoreGot]; · mt_exact hRestoreGot
    mt_exact hSeenInv'
  mt_intro %rb6 %hpcr6 %stk32' %hstk32' hR hEx hStk hBranch ⟨hSeen', ⟨hGot', hSeenInv'⟩⟩
  rw [show rb5ret.x30 = 0x10105f4#64 + 0x188#64 by reg_proj [rb5ret]]
  have hsp6 : rb6.sp = sp1 := by rw [hpcr6.2.2.2.2.2.2.2.2.2.2.2.2]; exact hsp5ret
  have hx19_6 : rb6.x19 = BitVec.ofNat 64 len := by rw [hpcr6.1]; reg_proj [rb5ret, rb5, rb4, rb3, rb2', rb2, rb1, rb0, hx19]
  have hx20_6 : rb6.x20 = 0x1020848#64 := by rw [hpcr6.2.1]; reg_proj [rb5ret, rb5, rb4, rb3, rb2', rb2, rb1, rb0, hx20]
  have hx21_6 : rb6.x21 = BitVec.ofNat 64 (count + 1) := by rw [hpcr6.2.2.1]; reg_proj [rb5ret, rb5]
  have hx22_6 : rb6.x22 = 0x1039480#64 := by rw [hpcr6.2.2.2.1]; reg_proj [rb5ret, rb5, rb4, rb3, rb2', rb2, rb1, rb0, hx22]
  have hx23_6 : rb6.x23 = BitVec.ofNat 64 nchunks := by rw [hpcr6.2.2.2.2.1]; reg_proj [rb5ret, rb5, rb4, rb3, rb2', rb2, rb1, rb0, hx23]
  have hx24_6 : rb6.x24 = 0x10394c0#64 := by rw [hpcr6.2.2.2.2.2.1]; reg_proj [rb5ret, rb5, rb4, rb3, rb2', rb2, rb1, rb0, hx24]
  have hx25_6 : rb6.x25 = 1#64 := by rw [hpcr6.2.2.2.2.2.2.1]; reg_proj [rb5ret, rb5, rb4, rb3, rb2', rb2, rb1, rb0, hx25]
  have hcnt' : countNonZero (seen.set idx 1#8) nchunks = count + 1 := by
    rw [countNonZero_set_one hidx (by omega) hseen_idx, hcnt]
  -- +0x188: cbnz w0, +0x158
  mt_cases hBranch as (hSome | hNone)
  · mt_cases hSome as ⟨%hx0_1, ⟨%m', ⟨hMsg', ⟨hRPo', ⟨hW0', ⟨hW1', ⟨hW2', ⟨hW3', ⟨hTok', %hVal'⟩⟩⟩⟩⟩⟩⟩⟩⟩
    mt_apply (wpStop_m_pure_later (i := 98) (pc' := 0x10105f4#64 + 0x158#64) (rb := rb6) (rb' := rb6)
      rfl rfl (ev_cbnz_w0_m30 1#64 (by reg_proj [hx0_1]) rfl))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_modintro; mt_intro _ hR
    mt_apply (intro_pure_hyp (Extra := FanoutExtra)
      (⟨hsp6, hx19_6, hx20_6, hx21_6, hx22_6, hx23_6, hx24_6, hx25_6,
        hstk32', by simp [hseenLen], by simp [hgotLen], hcnt', hVal'⟩ :
        rb6.sp = sp1 ∧ rb6.x19 = BitVec.ofNat 64 len ∧ rb6.x20 = 0x1020848#64 ∧
        rb6.x21 = BitVec.ofNat 64 (count + 1) ∧ rb6.x22 = 0x1039480#64 ∧
        rb6.x23 = BitVec.ofNat 64 nchunks ∧ rb6.x24 = 0x10394c0#64 ∧ rb6.x25 = 1#64 ∧
        stk32'.length = 32 ∧ (seen.set idx 1#8).length = 64 ∧ (got.set idx crcVal).length = 64 ∧
        countNonZero (seen.set idx 1#8) nchunks = count + 1 ∧ ValidRes dataBytes len nchunks m'))
    mt_intro hP'
    mt_specialize hIH with hExit %(count + 1) %rb6 %none %m' %stk32' %(seen.set idx 1#8) %(got.set idx crcVal)
      hP' hR hEx hStk hMsg' hTok' hSeen' hGot' hSeenInv' hRPo' hW0' hW1' hW2' hW3' hLb
    mt_frame
  · mt_cases hNone as ⟨%hx0_0, ⟨_, %hcnt_eq⟩⟩
    mt_apply (wpStop_m_pure (i := 98) (pc' := 0x10105f4#64 + 0x18c#64) (rb := rb6) (rb' := rb6)
      rfl rfl (ev_cbnz_w0_m30 0#64 (by reg_proj [hx0_0]) rfl))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    mt_apply (intro_pure_hyp (Extra := FanoutExtra)
      (⟨hsp6, hx19_6, by rw [hx21_6, hcnt_eq], hx23_6,
        by simp [hseenLen], by simp [hgotLen], by rw [hcnt', hcnt_eq]⟩ :
        rb6.sp = sp1 ∧ rb6.x19 = BitVec.ofNat 64 len ∧
        rb6.x21 = BitVec.ofNat 64 nchunks ∧ rb6.x23 = BitVec.ofNat 64 nchunks ∧
        (seen.set idx 1#8).length = 64 ∧ (got.set idx crcVal).length = 64 ∧
        countNonZero (seen.set idx 1#8) nchunks = nchunks))
    mt_intro hPExit
    mt_specialize hExit with %rb6 %(seen.set idx 1#8) %(got.set idx crcVal) hPExit hR hSeen' hGot' hSeenInv'
    mt_exact hExit

private theorem c_main_verify_loop
    {stop : MtState → List Arm64.Effect → Prop}
    {γ : FanoutHandle} {γWg : rt.WgHandle}
    {dataBytes : List (BitVec 8)} {len nchunks : Nat}
    {dqM : DFrac} {sp1 : BitVec 64} {got : List (BitVec 32)}
    (hlen_le : len ≤ 65536) (hdlen : dataBytes.length = 65536)
    (hnchunks : nchunks ≤ 64) (hnchunks_len : ∀ i, i < nchunks → i * 1024 < len)
    (hgotLen : got.length = 64)
    (hgotOk : ∀ k, k < nchunks → got[k]?.getD 0#32 = crc32Update 0#32 (chunkSlice dataBytes len k)) :
    ∀ (rem i : Nat) (_hrem : 1 ≤ rem) (_hsum : i + rem = nchunks) (rb : MachineRegs),
      rb.sp = sp1 →
      rb.x19 = BitVec.ofNat 64 len →
      rb.x20 = 0x1020874#64 + BitVec.ofNat 64 (i * 1024) →
      rb.x21 = 0#64 - BitVec.ofNat 64 (i * 1024) →
      rb.x22 = 0x10394c0#64 + BitVec.ofNat 64 (4 * i) →
      rb.x23 = BitVec.ofNat 64 rem →
      rb.x24 = BitVec.ofNat 64 ((i + 1) * 1024) →
      iprop(MainCtx rt γ γWg dataBytes len nchunks ∗
            regsOwnAt mainTid rb ∗
            ptsToBytes 0x1020874#64 dqM dataBytes ∗
            ptsToU32s (0x10394c0#64 + BitVec.ofNat 64 (4 * i)) (.own 1) ((got.take nchunks).drop i) ∗
            (∀ rb' : MachineRegs, ⌜rb'.sp = sp1⌝ -∗ regsOwnAt mainTid rb' -∗
              wpStop Program.pureMem stop mainTid ⊤ (0x10105f4#64 + 0x1e8#64))) ⊢
        wpStop Program.pureMem stop mainTid ⊤ (0x10105f4#64 + 0x1b0#64) := by
  have hCtxU : MainCtx rt γ γWg dataBytes len nchunks ⊢
      iprop(codeWords (Extra := FanoutExtra) 0x10105f4#64 mainWords ∗
            rt.RuntimeCode ∗
            erasedTrace) := by
    unfold MainCtx; rw [fanoutCtx_eq]
    mt_start as ⟨#hM, ⟨#u1, ⟨#hRT, ⟨#u2, ⟨#u3, ⟨#u4, ⟨#u5, #hEr⟩⟩⟩⟩⟩⟩⟩
    mt_splitl []; · mt_exact hM
    mt_splitl []; · mt_exact hRT
    mt_exact hEr
  intro rem
  induction rem with
  | zero => intro _ h; omega
  | succ rem' ih =>
    intro i _ hsum rb hsp hx19 hx20 hx21 hx22 hx23 hx24
    mt_start as ⟨#hMCtx, ⟨hR, ⟨hData, ⟨hGotRem, hK⟩⟩⟩⟩
    mt_apply (entails_cut hCtxU); mt_splitl []; · mt_exact hMCtx
    mt_intro ⟨#hCode, ⟨#hRT, #hEr⟩⟩
    -- +0x1b0: cmp x19, x24
    let rb1 : MachineRegs :=
      rb.setPState (AtomSep.subPState (BitVec.ofNat 64 len) (BitVec.ofNat 64 ((i + 1) * 1024)))
    mt_apply (wpStop_m_pure (i := 108) (pc' := 0x10105f4#64 + 0x1b4#64) (rb := rb) (rb' := rb1)
      rfl rfl (evalPure_cmp64 .x19 .x24 (by decide) rfl (by reg_proj [hx19]) (by reg_proj [hx24])))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- Split head `got[i]` from `(got.take nchunks).drop i`
    have hdrop_cons : (got.take nchunks).drop i =
        got[i]'(by omega) :: (got.take nchunks).drop (i + 1) := by
      have hi_take : i < (got.take nchunks).length := by simp [List.length_take, hgotLen]; omega
      rw [List.drop_eq_getElem_cons hi_take]
      simp [List.getElem_take]
    have haddr4 : 0x10394c0#64 + BitVec.ofNat 64 (4 * i) + 4#64 =
        0x10394c0#64 + BitVec.ofNat 64 (4 * (i + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    mt_apply (entails_cut (A := ptsToU32s (Extra := FanoutExtra) (0x10394c0#64 + BitVec.ofNat 64 (4 * i))
        (.own 1) ((got.take nchunks).drop i))
      (B := iprop(ptsTo32 (0x10394c0#64 + BitVec.ofNat 64 (4 * i)) (.own 1) (got[i]'(by omega)) ∗
                  ptsToU32s (0x10394c0#64 + BitVec.ofNat 64 (4 * (i + 1))) (.own 1) ((got.take nchunks).drop (i + 1))))
      (by rw [hdrop_cons, ptsToU32s_cons _ _ _ _ (by simp [List.length_drop, List.length_take, hgotLen]; omega), haddr4]))
    mt_splitl [hGotRem]; · mt_exact hGotRem
    mt_intro ⟨hGotHead, hGotTail⟩
    -- +0x1b4: ldr w25, [x22], #4
    mt_apply (wpStop_m_ldr32_postIdx (i := 109) (pc' := 0x10105f4#64 + 0x1b8#64)
      (ea := 0x10394c0#64 + BitVec.ofNat 64 (4 * i)) (off := 4#64) (v := got[i]'(by omega))
      (rn := .x22) (rt := .x25) (rb := rb1)
      rfl rfl rfl (by decide) (by decide) (by reg_proj [rb1, hx22]))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hGotHead]; · mt_exact hGotHead
    mt_intro ⟨hR, _⟩
    -- +0x1b8: csel x8, x19, x24, lo
    let endBv : BitVec 64 :=
      if (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 ((i + 1) * 1024)) then
        BitVec.ofNat 64 len else BitVec.ofNat 64 ((i + 1) * 1024)
    let rb2 : MachineRegs :=
      (rb1.writeReg64 .x22 (0x10394c0#64 + BitVec.ofNat 64 (4 * i) + 4#64)).writeReg64 .x25
        ((got[i]'(by omega)).zeroExtend 64)
    let rb3 : MachineRegs := rb2.writeReg64 .x8 endBv
    mt_apply (wpStop_m_pure (i := 110) (pc' := 0x10105f4#64 + 0x1bc#64) (rb := rb2) (rb' := rb3)
      rfl rfl (evalPure_csel64_CC .x19 .x24 (by decide) rfl
        (by reg_proj [rb2, rb1]) (by reg_proj [rb2, rb1, hx19]) (by reg_proj [rb2, rb1, hx24])))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- +0x1bc: mov w0, wzr
    let rb4 : MachineRegs := rb3.writeReg64 .x0 0#64
    mt_apply (wpStop_m_pure (i := 111) (pc' := 0x10105f4#64 + 0x1c0#64) (rb := rb3) (rb' := rb4)
      rfl rfl (evalPure_mov32_zero (by decide) rfl))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- +0x1c0: mov x1, x20
    let rb5 : MachineRegs := rb4.writeReg64 .x1 (0x1020874#64 + BitVec.ofNat 64 (i * 1024))
    mt_apply (wpStop_m_pure (i := 112) (pc' := 0x10105f4#64 + 0x1c4#64) (rb := rb4) (rb' := rb5)
      rfl rfl (evalPure_mov64 .x20 (by decide) rfl (by reg_proj [rb4, rb3, rb2, rb1, hx20])))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- +0x1c4: add x2, x8, x21
    have hi_len : i * 1024 < len := hnchunks_len i (by omega)
    have hclBv : endBv + (0#64 - BitVec.ofNat 64 (i * 1024)) = BitVec.ofNat 64 (chunkLen len i) :=
      bv_csel_chunkLen len i hlen_le (by omega) hi_len
    let rb6 : MachineRegs := rb5.writeReg64 .x2 (BitVec.ofNat 64 (chunkLen len i))
    mt_apply (wpStop_m_pure (i := 113) (pc' := 0x10105f4#64 + 0x1c8#64) (rb := rb5) (rb' := rb6)
      rfl rfl (evalPure_addReg64 .x8 .x21 (by decide) rfl
        (by reg_proj [rb5, rb4, rb3]) (by reg_proj [rb5, rb4, rb3, rb2, rb1, hx21]) hclBv))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- +0x1c8: bl mt_crc32_update
    mt_apply (wpStop_m_bl (i := 114) (dest := 0x1010268#64) (retAddr := 0x10105f4#64 + 0x1cc#64)
      (rb := rb6) rfl rfl (by decide) rfl rfl)
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- Focus chunk `i` from main's `dqM` share of `g_data`
    have hcl_eq : (chunkSlice dataBytes len i).length = chunkLen len i :=
      chunkSlice_length (dataBytes := dataBytes) (len := len) (i := i) (by omega)
    mt_apply (entails_cut (ptsToBytes_focus_chunk (Extra := FanoutExtra) 0x1020874#64 dqM
      dataBytes len i hdlen hlen_le (by omega)))
    mt_splitl [hData]; · mt_exact hData
    mt_intro ⟨hChunk, hRestoreChunk⟩
    let rb6ret : MachineRegs := rb6.writeReg64 .x30 (0x10105f4#64 + 0x1cc#64)
    mt_apply (rt.crc32_update_spec (pc := 0x1010268#64) (dq := dqM) (crc := 0#32)
      (bs := chunkSlice dataBytes len i) (buf := 0x1020874#64 + BitVec.ofNat 64 (i * 1024))
      (rb := rb6ret)
      rfl (by rw [hcl_eq]; unfold chunkLen; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)))
      (by reg_proj [rb6ret, rb6, rb5, rb4]; rfl) (by reg_proj [rb6ret, rb6, rb5])
      (by reg_proj [rb6ret, rb6, hcl_eq]))
    mt_splitl []; · mt_exact hRT
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hChunk]; · mt_exact hChunk
    mt_intro %rb7 %hpost7 hR hChunk
    rw [show rb6ret.x30 = 0x10105f4#64 + 0x1cc#64 by reg_proj [rb6ret]]
    obtain ⟨hx0_7, hpcr7⟩ := hpost7
    mt_specialize hRestoreChunk with hChunk
    have hsp7 : rb7.sp = sp1 := by rw [hpcr7.2.2.2.2.2.2.2.2.2.2.2.2]; reg_proj [rb6ret, rb6, rb5, rb4, rb3, rb2, rb1, hsp]
    have hx19_7 : rb7.x19 = BitVec.ofNat 64 len := by rw [hpcr7.1]; reg_proj [rb6ret, rb6, rb5, rb4, rb3, rb2, rb1, hx19]
    have hx20_7 : rb7.x20 = 0x1020874#64 + BitVec.ofNat 64 (i * 1024) := by rw [hpcr7.2.1]; reg_proj [rb6ret, rb6, rb5, rb4, rb3, rb2, rb1, hx20]
    have hx21_7 : rb7.x21 = 0#64 - BitVec.ofNat 64 (i * 1024) := by rw [hpcr7.2.2.1]; reg_proj [rb6ret, rb6, rb5, rb4, rb3, rb2, rb1, hx21]
    have hx22_7 : rb7.x22 = 0x10394c0#64 + BitVec.ofNat 64 (4 * (i + 1)) := by
      rw [hpcr7.2.2.2.1]; reg_proj [rb6ret, rb6, rb5, rb4, rb3, rb2, rb1, hx22, haddr4]
    have hx23_7 : rb7.x23 = BitVec.ofNat 64 (rem' + 1) := by rw [hpcr7.2.2.2.2.1]; reg_proj [rb6ret, rb6, rb5, rb4, rb3, rb2, rb1, hx23]
    have hx24_7 : rb7.x24 = BitVec.ofNat 64 ((i + 1) * 1024) := by rw [hpcr7.2.2.2.2.2.1]; reg_proj [rb6ret, rb6, rb5, rb4, rb3, rb2, rb1, hx24]
    have hgot_i : got[i]'(by omega) = crc32Update 0#32 (chunkSlice dataBytes len i) := by
      have h := hgotOk i (by omega)
      simpa [List.getElem?_eq_getElem (by omega : i < got.length)] using h
    have hx25_7 : rb7.x25 = (crc32Update 0#32 (chunkSlice dataBytes len i)).zeroExtend 64 := by
      rw [hpcr7.2.2.2.2.2.2.1]; reg_proj [rb6ret, rb6, rb5, rb4, rb3, rb2, hgot_i]
    -- +0x1cc: cmp w25, w0
    let crcV : BitVec 32 := crc32Update 0#32 (chunkSlice dataBytes len i)
    let rb8 : MachineRegs := rb7.setPState (AtomSep.subPState crcV crcV)
    mt_apply (wpStop_m_pure (i := 115) (pc' := 0x10105f4#64 + 0x1d0#64) (rb := rb7) (rb' := rb8)
      rfl rfl (evalPure_cmp32 .x25 .x0 (by decide) rfl
        (by reg_proj [hx25_7, crcV]; bv_omega) (by reg_proj [hx0_7, crcV]; bv_omega)))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- +0x1d0: b.ne +0x20c (not taken since crcV = crcV)
    mt_apply (wpStop_m_pure (i := 116) (pc' := 0x10105f4#64 + 0x1d4#64) (rb := rb8) (rb' := rb8)
      rfl rfl (evalPure_bCondNE 0x3c#64 false (a := crcV) (b := crcV)
        (by decide) (by reg_proj [rb8]) (bne_self_eq_false _) rfl))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- +0x1d4: sub x23, x23, #1
    let rb9 : MachineRegs := rb8.writeReg64 .x23 (BitVec.ofNat 64 rem')
    mt_apply (wpStop_m_pure (i := 117) (pc' := 0x10105f4#64 + 0x1d8#64) (rb := rb8) (rb' := rb9)
      rfl rfl (evalPure_subImm64 .x23 1#12 (a := BitVec.ofNat 64 (rem' + 1)) (by decide) rfl
        (by reg_proj [rb8, hx23_7])
        (by change BitVec.ofNat 64 (rem' + 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 rem'
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- +0x1d8: add x24, x24, #0x400
    let rb10 : MachineRegs := rb9.writeReg64 .x24 (BitVec.ofNat 64 ((i + 2) * 1024))
    mt_apply (wpStop_m_pure (i := 118) (pc' := 0x10105f4#64 + 0x1dc#64) (rb := rb9) (rb' := rb10)
      rfl rfl (evalPure_addImm64 .x24 0x400#12 false (a := BitVec.ofNat 64 ((i + 1) * 1024)) (by decide) rfl
        (by reg_proj [rb9, rb8, hx24_7])
        (by change BitVec.ofNat 64 ((i + 1) * 1024) + BitVec.ofNat 64 1024 = BitVec.ofNat 64 ((i + 2) * 1024)
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- +0x1dc: sub x21, x21, #0x400
    let rb11 : MachineRegs := rb10.writeReg64 .x21 (0#64 - BitVec.ofNat 64 ((i + 1) * 1024))
    mt_apply (wpStop_m_pure (i := 119) (pc' := 0x10105f4#64 + 0x1e0#64) (rb := rb10) (rb' := rb11)
      rfl rfl (evalPure_subImm64 .x21 0x400#12 (a := 0#64 - BitVec.ofNat 64 (i * 1024)) (by decide) rfl
        (by reg_proj [rb10, rb9, rb8, hx21_7])
        (by change (0#64 - BitVec.ofNat 64 (i * 1024)) - BitVec.ofNat 64 1024 = 0#64 - BitVec.ofNat 64 ((i + 1) * 1024)
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- +0x1e0: add x20, x20, #0x400
    let rb12 : MachineRegs := rb11.writeReg64 .x20 (0x1020874#64 + BitVec.ofNat 64 ((i + 1) * 1024))
    mt_apply (wpStop_m_pure (i := 120) (pc' := 0x10105f4#64 + 0x1e4#64) (rb := rb11) (rb' := rb12)
      rfl rfl (evalPure_addImm64 .x20 0x400#12 false (a := 0x1020874#64 + BitVec.ofNat 64 (i * 1024)) (by decide) rfl
        (by reg_proj [rb11, rb10, rb9, rb8, hx20_7])
        (by change (0x1020874#64 + BitVec.ofNat 64 (i * 1024)) + BitVec.ofNat 64 1024 = 0x1020874#64 + BitVec.ofNat 64 ((i + 1) * 1024)
            exact bv_add_chunk1024 0x1020874#64 i)))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    have hsp12 : rb12.sp = sp1 := by reg_proj [rb12, rb11, rb10, rb9, rb8, hsp7]
    have hx19_12 : rb12.x19 = BitVec.ofNat 64 len := by reg_proj [rb12, rb11, rb10, rb9, rb8, hx19_7]
    have hx20_12 : rb12.x20 = 0x1020874#64 + BitVec.ofNat 64 ((i + 1) * 1024) := by reg_proj [rb12]
    have hx21_12 : rb12.x21 = 0#64 - BitVec.ofNat 64 ((i + 1) * 1024) := by reg_proj [rb12, rb11]
    have hx22_12 : rb12.x22 = 0x10394c0#64 + BitVec.ofNat 64 (4 * (i + 1)) := by reg_proj [rb12, rb11, rb10, rb9, rb8, hx22_7]
    have hx23_12 : rb12.x23 = BitVec.ofNat 64 rem' := by reg_proj [rb12, rb11, rb10, rb9]
    have hx24_12 : rb12.x24 = BitVec.ofNat 64 ((i + 2) * 1024) := by reg_proj [rb12, rb11, rb10]
    -- +0x1e4: cbnz x23, +0x1b0
    cases rem' with
    | zero =>
      mt_apply (wpStop_m_pure (i := 121) (pc' := 0x10105f4#64 + 0x1e8#64) (rb := rb12) (rb' := rb12)
        rfl rfl (ev_cbnz_x23_m34 (v := 0#64) false (by reg_proj [hx23_12]) rfl rfl))
      mt_splitl []; · mt_exact hCode
      mt_splitl []; · mt_exact hEr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      mt_apply (intro_pure_hyp (Extra := FanoutExtra) (hsp12 : rb12.sp = sp1))
      mt_intro hPsp
      mt_specialize hK with %rb12 hPsp hR
      mt_exact hK
    | succ rem'' =>
      have hne0 : (BitVec.ofNat 64 (rem'' + 1) == 0#64) = false := by
        apply beq_false_of_ne
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem'' + 1 < 2 ^ 64)] at this
      mt_apply (wpStop_m_pure (i := 121) (pc' := 0x10105f4#64 + 0x1b0#64) (rb := rb12) (rb' := rb12)
        rfl rfl (ev_cbnz_x23_m34 (v := BitVec.ofNat 64 (rem'' + 1)) true
          (by reg_proj [hx23_12]) (by rw [hne0]; rfl) rfl))
      mt_splitl []; · mt_exact hCode
      mt_splitl []; · mt_exact hEr
      mt_splitl [hR]; · mt_exact hR
      mt_intro hR
      mt_apply (ih (i + 1) (by omega) (by omega) rb12 hsp12 hx19_12 hx20_12 hx21_12 hx22_12 hx23_12 hx24_12)
      mt_splitl []; · mt_exact hMCtx
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hRestoreChunk]; · mt_exact hRestoreChunk
      mt_splitl [hGotTail]; · mt_exact hGotTail
      mt_exact hK

private theorem c_main_epilogue
    {stop : MtState → List Arm64.Effect → Prop}
    {sp1 retPc v25 v24 v23 v22 v21 v20 v19 : BitVec 64} {rb : MachineRegs}
    (hsp16 : sp1.toNat % 16 = 0) (hsp : rb.sp = sp1) :
    iprop(codeWords (Extra := FanoutExtra) 0x10105f4#64 mainWords ∗
          erasedTrace ∗ regsOwnAt mainTid rb ∗
          SavedRegs sp1 retPc v25 v24 v23 v22 v21 v20 v19 ∗
          (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗
            wpStop Program.pureMem stop mainTid ⊤ retPc)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ (0x10105f4#64 + 0x1e8#64) := by
  unfold SavedRegs
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨⟨hS30, ⟨hS25, ⟨hS24, ⟨hS23, ⟨hS22, ⟨hS21, ⟨hS20, hS19⟩⟩⟩⟩⟩⟩⟩, hRet⟩⟩⟩⟩
  -- +0x1e8: ldp x20, x19, [sp, #0x50]
  mt_apply (wpStop_m_ldp64_sp (i := 122) (pc' := 0x10105f4#64 + 0x1ec#64)
    (sp1 := sp1) (off := 0x50#64) (off2 := 0x58#64) (rt1 := .x20) (rt2 := .x19)
    (v1 := v20) (v2 := v19) rfl rfl rfl (by decide) hsp16 hsp (add_off_eq sp1 _ _ _ rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hS20]; · mt_exact hS20
  mt_splitl [hS19]; · mt_exact hS19
  mt_intro ⟨hR, ⟨_, _⟩⟩
  -- +0x1ec: ldp x22, x21, [sp, #0x40]
  let rbE1 : MachineRegs := (rb.writeReg64 .x20 v20).writeReg64 .x19 v19
  have hspE1 : rbE1.sp = sp1 := by reg_proj [rbE1, hsp]
  mt_apply (wpStop_m_ldp64_sp (i := 123) (pc' := 0x10105f4#64 + 0x1f0#64)
    (sp1 := sp1) (off := 0x40#64) (off2 := 0x48#64) (rt1 := .x22) (rt2 := .x21)
    (v1 := v22) (v2 := v21) rfl rfl rfl (by decide) hsp16 hspE1 (add_off_eq sp1 _ _ _ rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hS22]; · mt_exact hS22
  mt_splitl [hS21]; · mt_exact hS21
  mt_intro ⟨hR, ⟨_, _⟩⟩
  -- +0x1f0: ldp x24, x23, [sp, #0x30]
  let rbE2 : MachineRegs := (rbE1.writeReg64 .x22 v22).writeReg64 .x21 v21
  have hspE2 : rbE2.sp = sp1 := by reg_proj [rbE2, hspE1]
  mt_apply (wpStop_m_ldp64_sp (i := 124) (pc' := 0x10105f4#64 + 0x1f4#64)
    (sp1 := sp1) (off := 0x30#64) (off2 := 0x38#64) (rt1 := .x24) (rt2 := .x23)
    (v1 := v24) (v2 := v23) rfl rfl rfl (by decide) hsp16 hspE2 (add_off_eq sp1 _ _ _ rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hS24]; · mt_exact hS24
  mt_splitl [hS23]; · mt_exact hS23
  mt_intro ⟨hR, ⟨_, _⟩⟩
  -- +0x1f4: ldp x30, x25, [sp, #0x20]
  let rbE3 : MachineRegs := (rbE2.writeReg64 .x24 v24).writeReg64 .x23 v23
  have hspE3 : rbE3.sp = sp1 := by reg_proj [rbE3, hspE2]
  mt_apply (wpStop_m_ldp64_sp (i := 125) (pc' := 0x10105f4#64 + 0x1f8#64)
    (sp1 := sp1) (off := 0x20#64) (off2 := 0x28#64) (rt1 := .x30) (rt2 := .x25)
    (v1 := retPc) (v2 := v25) rfl rfl rfl (by decide) hsp16 hspE3 (add_off_eq sp1 _ _ _ rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hS30]; · mt_exact hS30
  mt_splitl [hS25]; · mt_exact hS25
  mt_intro ⟨hR, ⟨_, _⟩⟩
  -- +0x1f8: add sp, sp, #0x60
  let rbE4 : MachineRegs := (rbE3.writeReg64 .x30 retPc).writeReg64 .x25 v25
  let rbEnd : MachineRegs := rbE4.writeReg64 .sp (sp1 + 0x60#64)
  mt_apply (wpStop_m_pure (i := 126) (pc' := 0x10105f4#64 + 0x1fc#64) (rb := rbE4) (rb' := rbEnd)
    rfl rfl (evalPure_addImm64 .sp 0x60#12 false (by decide) rfl (by reg_proj [rbE4, hspE3]) rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x1fc: ret
  mt_apply (wpStop_m_pure (i := 127) (pc' := retPc) (rb := rbEnd) (rb' := rbEnd)
    rfl rfl (evalPure_ret (by decide) (by reg_proj [rbEnd, rbE4])))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  mt_specialize hRet with %rbEnd hR
  mt_exact hRet

private theorem c_main_at_18c
    {stop : MtState → List Arm64.Effect → Prop}
    {γ : FanoutHandle} {γWg : rt.WgHandle}
    {dataBytes : List (BitVec 8)} {len nchunks : Nat}
    {sp1 retPc v25 v24 v23 v22 v21 v20 v19 : BitVec 64}
    (hlen_le : len ≤ 65536) (hdlen : dataBytes.length = 65536)
    (hnchunks_le : nchunks ≤ 64) (hnchunks_len : ∀ i, i < nchunks → i * 1024 < len)
    (hsp1_16 : sp1.toNat % 16 = 0) :
    iprop(MainCtx rt γ γWg dataBytes len nchunks ∗
          ptsToBytes 0x1020874#64 (.own (Qp.half 1)) dataBytes ∗
          SavedRegs sp1 retPc v25 v24 v23 v22 v21 v20 v19 ∗
          (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗
            wpStop Program.pureMem stop mainTid ⊤ retPc)) ⊢
    iprop(∀ (rbE : MachineRegs) (seenE : List (BitVec 8)) (gotE : List (BitVec 32)),
      ⌜rbE.sp = sp1 ∧ rbE.x19 = BitVec.ofNat 64 len ∧
       rbE.x21 = BitVec.ofNat 64 nchunks ∧ rbE.x23 = BitVec.ofNat 64 nchunks ∧
       seenE.length = 64 ∧ gotE.length = 64 ∧ countNonZero seenE nchunks = nchunks⌝ -∗
      regsOwnAt mainTid rbE -∗
      ptsToBytes 0x1039480#64 (.own 1) seenE -∗
      ptsToU32s 0x10394c0#64 (.own 1) gotE -∗
      seenResInv γ.tok dataBytes len nchunks seenE gotE -∗
      wpStop Program.pureMem stop mainTid ⊤ (0x10105f4#64 + 0x18c#64)) := by
  have hCtxUE : MainCtx rt γ γWg dataBytes len nchunks ⊢
      iprop(codeWords (Extra := FanoutExtra) 0x10105f4#64 mainWords ∗ erasedTrace) := by
    unfold MainCtx; rw [fanoutCtx_eq]
    mt_start as ⟨#hM, ⟨#u1, ⟨#u2, ⟨#u3, ⟨#u4, ⟨#u5, ⟨#u6, #hEr⟩⟩⟩⟩⟩⟩⟩
    mt_splitl []; · mt_exact hM
    mt_exact hEr
  mt_start as ⟨#hMCtxE, ⟨hDM, ⟨hSaved, hRetE⟩⟩⟩
  mt_intro %rbE %seenE %gotE %hPE hRE hSeenE hGotE hSInvE
  obtain ⟨hspE, hx19E, hx21E, hx23E, hseenELen, hgotELen, hcntE⟩ := hPE
  mt_apply (entails_cut hCtxUE); mt_splitl []; · mt_exact hMCtxE
  mt_intro ⟨#hCodeE, #hErE⟩
  -- +0x18c: cmp x21, x23
  let rbE1 : MachineRegs :=
    rbE.setPState (AtomSep.subPState (BitVec.ofNat 64 nchunks) (BitVec.ofNat 64 nchunks))
  mt_apply (wpStop_m_pure (i := 99) (pc' := 0x10105f4#64 + 0x190#64) (rb := rbE) (rb' := rbE1)
    rfl rfl (evalPure_cmp64 .x21 .x23 (by decide) rfl (by reg_proj [hx21E]) (by reg_proj [hx23E])))
  mt_splitl []; · mt_exact hCodeE
  mt_splitl []; · mt_exact hErE
  mt_splitl [hRE]; · mt_exact hRE
  mt_intro hRE
  -- +0x190: b.ne +0x218 (not taken)
  mt_apply (wpStop_m_pure (i := 100) (pc' := 0x10105f4#64 + 0x194#64) (rb := rbE1) (rb' := rbE1)
    rfl rfl (evalPure_bCondNE 0x88#64 false (a := BitVec.ofNat 64 nchunks) (b := BitVec.ofNat 64 nchunks)
      (by decide) (by reg_proj [rbE1]) (bne_self_eq_false _) rfl))
  mt_splitl []; · mt_exact hCodeE
  mt_splitl []; · mt_exact hErE
  mt_splitl [hRE]; · mt_exact hRE
  mt_intro hRE
  -- +0x194: cbz x23, +0x1e8
  by_cases hncE0 : nchunks = 0
  · mt_apply (wpStop_m_pure (i := 101) (pc' := 0x10105f4#64 + 0x1e8#64) (rb := rbE1) (rb' := rbE1)
      rfl rfl (ev_cbz_x23_54 (v := 0#64) true
        (by reg_proj [rbE1, hx23E, hncE0]) rfl rfl))
    mt_splitl []; · mt_exact hCodeE
    mt_splitl []; · mt_exact hErE
    mt_splitl [hRE]; · mt_exact hRE
    mt_intro hRE
    mt_apply (c_main_epilogue (sp1 := sp1) (retPc := retPc)
      (v25 := v25) (v24 := v24) (v23 := v23) (v22 := v22)
      (v21 := v21) (v20 := v20) (v19 := v19) (rb := rbE1) hsp1_16 hspE)
    mt_splitl []; · mt_exact hCodeE
    mt_splitl []; · mt_exact hErE
    mt_splitl [hRE]; · mt_exact hRE
    mt_splitl [hSaved]; · mt_exact hSaved
    mt_exact hRetE
  · have hncE_ne : (BitVec.ofNat 64 nchunks == 0#64) = false := by
      apply beq_false_of_ne
      intro h; have := congrArg BitVec.toNat h
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nchunks < 2 ^ 64)] at this
      omega
    mt_apply (wpStop_m_pure (i := 101) (pc' := 0x10105f4#64 + 0x198#64) (rb := rbE1) (rb' := rbE1)
      rfl rfl (ev_cbz_x23_54 false (by reg_proj [rbE1, hx23E]) hncE_ne rfl))
    mt_splitl []; · mt_exact hCodeE
    mt_splitl []; · mt_exact hErE
    mt_splitl [hRE]; · mt_exact hRE
    mt_intro hRE
    mt_apply (entails_cut (seenResInv_all_got γ.tok dataBytes len nchunks seenE gotE hcntE))
    mt_splitl [hSInvE]; · mt_exact hSInvE
    mt_intro %hgotOk
    mt_apply (entails_cut (ptsToU32s_take_drop (Extra := FanoutExtra) 0x10394c0#64 (.own 1)
      nchunks gotE (by omega) (by omega)))
    mt_splitl [hGotE]; · mt_exact hGotE
    mt_intro ⟨hGotTake, _⟩
    -- +0x198: mov x21, xzr
    let rbV1 : MachineRegs := rbE1.writeReg64 .x21 0#64
    mt_apply (wpStop_m_pure (i := 102) (pc' := 0x10105f4#64 + 0x19c#64) (rb := rbE1) (rb' := rbV1)
      rfl rfl (ev_mov_x21_xzr rfl))
    mt_splitl []; · mt_exact hCodeE
    mt_splitl []; · mt_exact hErE
    mt_splitl [hRE]; · mt_exact hRE
    mt_intro hRE
    -- +0x19c..+0x1a0: nop; adr x20, g_data
    mt_apply (wpStop_m_nop_adr (i := 103) (rd := .x20) (target := 0x1020874#64)
      (pc' := 0x10105f4#64 + 0x1a4#64) (rb := rbV1) rfl rfl rfl rfl rfl (by decide) rfl rfl)
    mt_splitl []; · mt_exact hCodeE
    mt_splitl []; · mt_exact hErE
    mt_splitl [hRE]; · mt_exact hRE
    mt_intro hRE
    -- +0x1a4..+0x1a8: nop; adr x22, g_got
    let rbV1a : MachineRegs := rbV1.writeReg64 .x20 0x1020874#64
    mt_apply (wpStop_m_nop_adr (i := 105) (rd := .x22) (target := 0x10394c0#64)
      (pc' := 0x10105f4#64 + 0x1ac#64) (rb := rbV1a) rfl rfl rfl rfl rfl (by decide) rfl rfl)
    mt_splitl []; · mt_exact hCodeE
    mt_splitl []; · mt_exact hErE
    mt_splitl [hRE]; · mt_exact hRE
    mt_intro hRE
    -- +0x1ac: mov w24, #0x400
    let rbV1b : MachineRegs := rbV1a.writeReg64 .x22 0x10394c0#64
    let rbV2 : MachineRegs := rbV1b.writeReg64 .x24 1024#64
    mt_apply (wpStop_m_pure (i := 107) (pc' := 0x10105f4#64 + 0x1b0#64) (rb := rbV1b) (rb' := rbV2)
      rfl rfl (evalPure_movz32 0x400#16 0 (by decide) rfl rfl))
    mt_splitl []; · mt_exact hCodeE
    mt_splitl []; · mt_exact hErE
    mt_splitl [hRE]; · mt_exact hRE
    mt_intro hRE
    have hspV2 : rbV2.sp = sp1 := by reg_proj [rbV2, rbV1b, rbV1a, rbV1, rbE1, hspE]
    have hx19V2 : rbV2.x19 = BitVec.ofNat 64 len := by reg_proj [rbV2, rbV1b, rbV1a, rbV1, rbE1, hx19E]
    have hx20V2 : rbV2.x20 = 0x1020874#64 + BitVec.ofNat 64 (0 * 1024) := by reg_proj [rbV2, rbV1b, rbV1a]; rfl
    have hx21V2 : rbV2.x21 = 0#64 - BitVec.ofNat 64 (0 * 1024) := by reg_proj [rbV2, rbV1b, rbV1a, rbV1]; rfl
    have hx22V2 : rbV2.x22 = 0x10394c0#64 + BitVec.ofNat 64 (4 * 0) := by reg_proj [rbV2, rbV1b]; rfl
    have hx23V2 : rbV2.x23 = BitVec.ofNat 64 nchunks := by reg_proj [rbV2, rbV1b, rbV1a, rbV1, rbE1, hx23E]
    have hx24V2 : rbV2.x24 = BitVec.ofNat 64 ((0 + 1) * 1024) := by reg_proj [rbV2]
    mt_apply (c_main_verify_loop rt (stop := stop) (γ := γ) (γWg := γWg)
      (dataBytes := dataBytes) (len := len) (nchunks := nchunks) (dqM := .own (Qp.half 1))
      (sp1 := sp1) (got := gotE) hlen_le hdlen hnchunks_le hnchunks_len hgotELen hgotOk
      nchunks 0 (by omega) (by omega) rbV2 hspV2 hx19V2 hx20V2 hx21V2 hx22V2 hx23V2 hx24V2)
    rw [show (0x10394c0#64 : BitVec 64) + BitVec.ofNat 64 (4 * 0) = 0x10394c0#64 from rfl, List.drop_zero]
    mt_splitl []; · mt_exact hMCtxE
    mt_splitl [hRE]; · mt_exact hRE
    mt_splitl [hDM]; · mt_exact hDM
    mt_splitl [hGotTake]; · mt_exact hGotTake
    mt_intro %rbF %hspF hRF
    mt_apply (c_main_epilogue (sp1 := sp1) (retPc := retPc)
      (v25 := v25) (v24 := v24) (v23 := v23) (v22 := v22)
      (v21 := v21) (v20 := v20) (v19 := v19) (rb := rbF) hsp1_16 hspF)
    mt_splitl []; · mt_exact hCodeE
    mt_splitl []; · mt_exact hErE
    mt_splitl [hRF]; · mt_exact hRF
    mt_splitl [hSaved]; · mt_exact hSaved
    mt_exact hRetE

private theorem c_main_recv_from_128
    {stop : MtState → List Arm64.Effect → Prop}
    {γ : FanoutHandle} {γWg : rt.WgHandle}
    {dataBytes : List (BitVec 8)} {len nchunks : Nat}
    {sp1 retPc v25 v24 v23 v22 v21 v20 v19 : BitVec 64} {oldRes : MtMsg}
    {rbC2 : MachineRegs} {stk32_2 : List (BitVec 8)}
    (hlen_le : len ≤ 65536) (hdlen : dataBytes.length = 65536)
    (hnchunks_le : nchunks ≤ 64) (hnchunks_len : ∀ i, i < nchunks → i * 1024 < len)
    (hsp1_16 : sp1.toNat % 16 = 0)
    (hspC2 : rbC2.sp = sp1) (hx19C2 : rbC2.x19 = BitVec.ofNat 64 len)
    (hx20C2 : rbC2.x20 = 0x1020848#64) (hx23C2 : rbC2.x23 = BitVec.ofNat 64 nchunks)
    (hstk32_2 : stk32_2.length = 32) :
    iprop(MainCtx rt γ γWg dataBytes len nchunks ∗
          regsOwnAt mainTid rbC2 ∗ exclMonAt mainTid none ∗
          ptsToBytes (sp1 - 32#64) (.own 1) stk32_2 ∗
          ghostHalf γ.rPop 0 ∗
          ghostHalf γ.w0 0 ∗ ghostHalf γ.w1 0 ∗ ghostHalf γ.w2 0 ∗ ghostHalf γ.w3 0 ∗
          monoNatLb γ.jPop nchunks ∗
          ptsToMsg (sp1 + 8#64) (.own 1) oldRes ∗
          ptsToBytes 0x1020874#64 (.own (Qp.half 1)) dataBytes ∗
          ptsToBytes 0x1039480#64 (.own 1) (List.replicate 64 0#8) ∗
          ptsToU32s 0x10394c0#64 (.own 1) (List.replicate 64 0#32) ∗
          seenResInv γ.tok dataBytes len nchunks (List.replicate 64 0#8) (List.replicate 64 0#32) ∗
          SavedRegs sp1 retPc v25 v24 v23 v22 v21 v20 v19 ∗
          (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗
            wpStop Program.pureMem stop mainTid ⊤ retPc)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ (0x10105f4#64 + 0x128#64) := by
  have hCtxU : MainCtx rt γ γWg dataBytes len nchunks ⊢
      iprop(codeWords (Extra := FanoutExtra) 0x10105f4#64 mainWords ∗
            rt.RuntimeCode ∗
            rt.Chan N_res_mu N_res_seq 0x1020848#64 0x1030e78#64 64 (resGhost γ dataBytes len nchunks) ∗
            AcctInv N_acct γ nchunks ∗
            erasedTrace) := by
    unfold MainCtx; rw [fanoutCtx_eq]
    mt_start as ⟨#hM, ⟨#u1, ⟨#hRT, ⟨#u2, ⟨#hRI, ⟨#u3, ⟨#hAc, #hEr⟩⟩⟩⟩⟩⟩⟩
    mt_splitl []; · mt_exact hM
    mt_splitl []; · mt_exact hRT
    mt_splitl []; · mt_exact hRI
    mt_splitl []; · mt_exact hAc
    mt_exact hEr
  mt_start as ⟨#hMCtx', ⟨hR, ⟨hEx, ⟨hStk32, ⟨hRPo0, ⟨hW0', ⟨hW1', ⟨hW2', ⟨hW3', ⟨#hLb, ⟨hRMsg0, ⟨hDataM0, ⟨hSeen0, ⟨hGot0, ⟨hSInv0, ⟨hSaved, hRet'⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut hCtxU); mt_splitl []; · mt_exact hMCtx'
  mt_intro ⟨#hCode', ⟨#hRT', ⟨#hRI', ⟨#hAc', #hEr'⟩⟩⟩⟩
  -- +0x128: add x1, sp, #8
  let rbD1 : MachineRegs := rbC2.writeReg64 .x1 (sp1 + 8#64)
  mt_apply (wpStop_m_pure (i := 74) (pc' := 0x10105f4#64 + 0x12c#64) (rb := rbC2) (rb' := rbD1)
    rfl rfl (ev_add_x1_sp8 rfl (by reg_proj [hspC2]) rfl))
  mt_splitl []; · mt_exact hCode'
  mt_splitl []; · mt_exact hEr'
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x12c: mov x0, x20
  let rbD2 : MachineRegs := rbD1.writeReg64 .x0 0x1020848#64
  mt_apply (wpStop_m_pure (i := 75) (pc' := 0x10105f4#64 + 0x130#64) (rb := rbD1) (rb' := rbD2)
    rfl rfl (ev_mov_x0_x20 rfl (by reg_proj [rbD1, hx20C2])))
  mt_splitl []; · mt_exact hCode'
  mt_splitl []; · mt_exact hEr'
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x130: bl mt_chan_recv
  mt_apply (wpStop_m_bl (i := 76) (dest := 0x1010410#64) (retAddr := 0x10105f4#64 + 0x134#64)
    (rb := rbD2) rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode'
  mt_splitl []; · mt_exact hEr'
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  let rbD2ret : MachineRegs := rbD2.writeReg64 .x30 (0x10105f4#64 + 0x134#64)
  have hspD2ret : rbD2ret.sp = sp1 := by reg_proj [rbD2ret, rbD2, rbD1, hspC2]
  mt_apply (rt.chan_recv_spec (N_mu := N_res_mu) (N_seq := N_res_seq) (E := ⊤)
    (pc := 0x1010410#64) (ch := 0x1020848#64) (buf := 0x1030e78#64) (out := sp1 + 8#64) (cap := 64)
    (oldOut := oldRes) (UserGhost := resGhost γ dataBytes len nchunks)
    (P_in := iprop(AcctInv N_acct γ nchunks ∗ ghostHalf γ.rPop 0 ∗
                   ghostHalf γ.w0 0 ∗ ghostHalf γ.w1 0 ∗ ghostHalf γ.w2 0 ∗ ghostHalf γ.w3 0 ∗
                   monoNatLb γ.jPop nchunks))
    (Q_some := fun m' => iprop(ghostHalf γ.rPop 1 ∗
                               ghostHalf γ.w0 0 ∗ ghostHalf γ.w1 0 ∗ ghostHalf γ.w2 0 ∗ ghostHalf γ.w3 0 ∗
                               setElem γ.tok m'.1.toNat ∗ ⌜ValidRes dataBytes len nchunks m'⌝))
    (Q_none := iprop(⌜0 = nchunks⌝))
    (F := iprop(emp))
    (rb := rbD2ret) (r := none) (stkBs := stk32_2)
    rfl (Namespace.sub_top _) (Namespace.sub_top _)
    (by rw [hspD2ret]; exact hsp1_16)
    (by reg_proj [rbD2ret, rbD2]) (by reg_proj [rbD2ret, rbD2, rbD1]) hstk32_2
    (fun m' q' cl => res_recv_some_shift (count := 0) m' q' cl)
    (res_recv_closed_shift (count := 0) (Namespace.sub_top _)))
  rw [hspD2ret]
  mt_splitl []; · mt_exact hRT'
  mt_splitl []; · mt_exact hRI'
  mt_splitl []; · mt_exact hEr'
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hStk32]; · mt_exact hStk32
  mt_splitl [hRMsg0]; · mt_exact hRMsg0
  mt_splitl [hRPo0, hW0', hW1', hW2', hW3']
  · mt_splitl []; · mt_exact hAc'
    mt_splitl [hRPo0]; · mt_exact hRPo0
    mt_splitl [hW0']; · mt_exact hW0'
    mt_splitl [hW1']; · mt_exact hW1'
    mt_splitl [hW2']; · mt_exact hW2'
    mt_splitl [hW3']; · mt_exact hW3'
    mt_exact hLb
  mt_splitl []; · mt_frame
  mt_intro %rbD3 %hpcrD3 %stk32_3 %hstk32_3 hR hEx hStk32 hBranch _
  rw [show rbD2ret.x30 = 0x10105f4#64 + 0x134#64 by reg_proj [rbD2ret]]
  have hspD3 : rbD3.sp = sp1 := by rw [hpcrD3.2.2.2.2.2.2.2.2.2.2.2.2]; exact hspD2ret
  have hx19D3 : rbD3.x19 = BitVec.ofNat 64 len := by rw [hpcrD3.1]; reg_proj [rbD2ret, rbD2, rbD1, hx19C2]
  have hx23D3 : rbD3.x23 = BitVec.ofNat 64 nchunks := by rw [hpcrD3.2.2.2.2.1]; reg_proj [rbD2ret, rbD2, rbD1, hx23C2]
  -- +0x134: mov x21, xzr
  let rbD4 : MachineRegs := rbD3.writeReg64 .x21 0#64
  mt_apply (wpStop_m_pure (i := 77) (pc' := 0x10105f4#64 + 0x138#64) (rb := rbD3) (rb' := rbD4)
    rfl rfl (ev_mov_x21_xzr rfl))
  mt_splitl []; · mt_exact hCode'
  mt_splitl []; · mt_exact hEr'
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- Shared continuation from +0x18c
  mt_apply (entails_cut (c_main_at_18c rt (stop := stop) (γ := γ) (γWg := γWg)
    (dataBytes := dataBytes) (len := len) (nchunks := nchunks) (sp1 := sp1) (retPc := retPc)
    (v25 := v25) (v24 := v24) (v23 := v23) (v22 := v22) (v21 := v21) (v20 := v20) (v19 := v19)
    hlen_le hdlen hnchunks_le hnchunks_len hsp1_16))
  mt_splitl [hDataM0, hSaved, hRet']
  · mt_splitl []; · mt_exact hMCtx'
    mt_splitl [hDataM0]; · mt_exact hDataM0
    mt_splitl [hSaved]; · mt_exact hSaved
    mt_exact hRet'
  mt_intro hCont18c
  -- +0x138: cbz w0, +0x18c
  mt_cases hBranch as (hSome | hNone)
  · mt_cases hSome as ⟨%hx0_1, ⟨%m0, ⟨hRMsg0', ⟨hRPo1, ⟨hW0'', ⟨hW1'', ⟨hW2'', ⟨hW3'', ⟨hTok0, %hVal0⟩⟩⟩⟩⟩⟩⟩⟩⟩
    mt_apply (wpStop_m_pure (i := 78) (pc' := 0x10105f4#64 + 0x13c#64) (rb := rbD4) (rb' := rbD4)
      rfl rfl (ev_cbz_w0_54 1#64 (by reg_proj [rbD4, hx0_1]) rfl))
    mt_splitl []; · mt_exact hCode'
    mt_splitl []; · mt_exact hEr'
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- +0x13c..+0x154: x22 := g_seen, x24 := g_got, x25 := 1, x20 := g_results
    mt_apply (wpStop_m_nop_adr (i := 79) (rd := .x22) (target := 0x1039480#64)
      (pc' := 0x10105f4#64 + 0x144#64) (rb := rbD4) rfl rfl rfl rfl rfl (by decide) rfl rfl)
    mt_splitl []; · mt_exact hCode'
    mt_splitl []; · mt_exact hEr'
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    let rbD4a : MachineRegs := rbD4.writeReg64 .x22 0x1039480#64
    mt_apply (wpStop_m_nop_adr (i := 81) (rd := .x24) (target := 0x10394c0#64)
      (pc' := 0x10105f4#64 + 0x14c#64) (rb := rbD4a) rfl rfl rfl rfl rfl (by decide) rfl rfl)
    mt_splitl []; · mt_exact hCode'
    mt_splitl []; · mt_exact hEr'
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    let rbD4b : MachineRegs := rbD4a.writeReg64 .x24 0x10394c0#64
    let rbD5 : MachineRegs := rbD4b.writeReg64 .x25 1#64
    mt_apply (wpStop_m_pure (i := 83) (pc' := 0x10105f4#64 + 0x150#64) (rb := rbD4b) (rb' := rbD5)
      rfl rfl (evalPure_movz32 1#16 0 (by decide) rfl rfl))
    mt_splitl []; · mt_exact hCode'
    mt_splitl []; · mt_exact hEr'
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    mt_apply (wpStop_m_nop_adr (i := 84) (rd := .x20) (target := 0x1020848#64)
      (pc' := 0x10105f4#64 + 0x158#64) (rb := rbD5) rfl rfl rfl rfl rfl (by decide) rfl rfl)
    mt_splitl []; · mt_exact hCode'
    mt_splitl []; · mt_exact hEr'
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    let rbD6 : MachineRegs := rbD5.writeReg64 .x20 0x1020848#64
    mt_apply (entails_cut (c_main_recv_loop rt (stop := stop) (γ := γ) (γWg := γWg)
      (dataBytes := dataBytes) (len := len) (nchunks := nchunks) (sp1 := sp1) hnchunks_le hsp1_16))
    mt_splitl [hCont18c]
    · mt_splitl []; · mt_exact hMCtx'
      mt_exact hCont18c
    mt_intro hRLoop
    have hspD6 : rbD6.sp = sp1 := by reg_proj [rbD6, rbD5, rbD4b, rbD4a, rbD4, hspD3]
    have hx19D6 : rbD6.x19 = BitVec.ofNat 64 len := by reg_proj [rbD6, rbD5, rbD4b, rbD4a, rbD4, hx19D3]
    have hx20D6 : rbD6.x20 = 0x1020848#64 := by reg_proj [rbD6]
    have hx21D6 : rbD6.x21 = BitVec.ofNat 64 0 := by reg_proj [rbD6, rbD5, rbD4b, rbD4a, rbD4]
    have hx22D6 : rbD6.x22 = 0x1039480#64 := by reg_proj [rbD6, rbD5, rbD4b, rbD4a]
    have hx23D6 : rbD6.x23 = BitVec.ofNat 64 nchunks := by reg_proj [rbD6, rbD5, rbD4b, rbD4a, rbD4, hx23D3]
    have hx24D6 : rbD6.x24 = 0x10394c0#64 := by reg_proj [rbD6, rbD5, rbD4b]
    have hx25D6 : rbD6.x25 = 1#64 := by reg_proj [rbD6, rbD5]
    mt_apply (intro_pure_hyp (Extra := FanoutExtra)
      (⟨hspD6, hx19D6, hx20D6, hx21D6, hx22D6, hx23D6, hx24D6, hx25D6, hstk32_3,
        List.length_replicate, List.length_replicate,
        countNonZero_replicate_zero 64 nchunks, hVal0⟩ :
        rbD6.sp = sp1 ∧ rbD6.x19 = BitVec.ofNat 64 len ∧ rbD6.x20 = 0x1020848#64 ∧
        rbD6.x21 = BitVec.ofNat 64 0 ∧ rbD6.x22 = 0x1039480#64 ∧
        rbD6.x23 = BitVec.ofNat 64 nchunks ∧ rbD6.x24 = 0x10394c0#64 ∧ rbD6.x25 = 1#64 ∧
        stk32_3.length = 32 ∧ (List.replicate 64 (0#8 : BitVec 8)).length = 64 ∧
        (List.replicate 64 (0#32 : BitVec 32)).length = 64 ∧
        countNonZero (List.replicate 64 0#8) nchunks = 0 ∧ ValidRes dataBytes len nchunks m0))
    mt_intro hPD6
    mt_specialize hRLoop with %0 %rbD6 %none %m0 %stk32_3 %(List.replicate 64 0#8) %(List.replicate 64 0#32)
      hPD6 hR hEx hStk32 hRMsg0' hTok0 hSeen0 hGot0 hSInv0 hRPo1 hW0'' hW1'' hW2'' hW3'' hLb
    mt_exact hRLoop
  · mt_cases hNone as ⟨%hx0_0, ⟨_, %hnc_zero⟩⟩
    mt_apply (wpStop_m_pure (i := 78) (pc' := 0x10105f4#64 + 0x18c#64) (rb := rbD4) (rb' := rbD4)
      rfl rfl (ev_cbz_w0_54 0#64 (by reg_proj [rbD4, hx0_0]) rfl))
    mt_splitl []; · mt_exact hCode'
    mt_splitl []; · mt_exact hEr'
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    mt_apply (intro_pure_hyp (Extra := FanoutExtra)
      (⟨by reg_proj [rbD4, hspD3], by reg_proj [rbD4, hx19D3], by rw [← hnc_zero]; reg_proj [rbD4],
        by reg_proj [rbD4, hx23D3], List.length_replicate, List.length_replicate,
        by rw [countNonZero_replicate_zero, hnc_zero]⟩ :
        rbD4.sp = sp1 ∧ rbD4.x19 = BitVec.ofNat 64 len ∧
        rbD4.x21 = BitVec.ofNat 64 nchunks ∧ rbD4.x23 = BitVec.ofNat 64 nchunks ∧
        (List.replicate 64 (0#8 : BitVec 8)).length = 64 ∧
        (List.replicate 64 (0#32 : BitVec 32)).length = 64 ∧
        countNonZero (List.replicate 64 0#8) nchunks = nchunks))
    mt_intro hPD4
    mt_specialize hCont18c with %rbD4 %(List.replicate 64 0#8) %(List.replicate 64 0#32)
      hPD4 hR hSeen0 hGot0 hSInv0
    mt_exact hCont18c

private theorem c_main_after_send
    {stop : MtState → List Arm64.Effect → Prop}
    {γ : FanoutHandle} {γWg : rt.WgHandle}
    {dataBytes : List (BitVec 8)} {len nchunks : Nat}
    {sp1 retPc v25 v24 v23 v22 v21 v20 v19 : BitVec 64} {oldRes : MtMsg}
    (hlen_le : len ≤ 65536) (hdlen : dataBytes.length = 65536)
    (hnchunks_le : nchunks ≤ 64) (hnchunks_len : ∀ i, i < nchunks → i * 1024 < len)
    (hsp1_16 : sp1.toNat % 16 = 0) :
    iprop(MainCtx rt γ γWg dataBytes len nchunks ∗
          rt.WgAdder γWg 4 ∗ rt.WgWaiter γWg ∗
          ghostHalf γ.rPop 0 ∗
          ptsToMsg (sp1 + 8#64) (.own 1) oldRes ∗
          ptsToBytes 0x1020874#64 (.own (Qp.half 1)) dataBytes ∗
          ptsToBytes 0x1039480#64 (.own 1) (List.replicate 64 0#8) ∗
          ptsToU32s 0x10394c0#64 (.own 1) (List.replicate 64 0#32) ∗
          seenResInv γ.tok dataBytes len nchunks (List.replicate 64 0#8) (List.replicate 64 0#32) ∗
          SavedRegs sp1 retPc v25 v24 v23 v22 v21 v20 v19 ∗
          (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗
            wpStop Program.pureMem stop mainTid ⊤ retPc)) ⊢
    iprop(∀ (rbP : MachineRegs) (stk64P : List (BitVec 8)),
      ⌜rbP.sp = sp1 ∧ rbP.x19 = BitVec.ofNat 64 len ∧
       rbP.x23 = BitVec.ofNat 64 nchunks ∧ stk64P.length = 64⌝ -∗
      regsOwnAt mainTid rbP -∗ exclMonAt mainTid none -∗
      ptsToBytes (sp1 - 64#64) (.own 1) stk64P -∗
      ghostHalf γ.jSent nchunks -∗ ghostHalf γ.jClosed 0 -∗
      wpStop Program.pureMem stop mainTid ⊤ (0x10105f4#64 + 0x100#64)) := by
  have hCtxU : MainCtx rt γ γWg dataBytes len nchunks ⊢
      iprop(codeWords (Extra := FanoutExtra) 0x10105f4#64 mainWords ∗
            rt.RuntimeCode ∗
            rt.Chan N_jobs_mu N_jobs_seq 0x1020820#64 0x1030878#64 64 (jobsGhost γ 0x1020874#64 len nchunks) ∗
            rt.Chan N_res_mu N_res_seq 0x1020848#64 0x1030e78#64 64 (resGhost γ dataBytes len nchunks) ∗
            rt.WaitGroup N_wg 0x1020870#64 γWg 4 (workerPost γ nchunks) ∗
            erasedTrace) := by
    unfold MainCtx; rw [fanoutCtx_eq]
    mt_start as ⟨#hM, ⟨#u1, ⟨#hRT, ⟨#hJI, ⟨#hRI, ⟨#hWI, ⟨#u2, #hEr⟩⟩⟩⟩⟩⟩⟩
    mt_splitl []; · mt_exact hM
    mt_splitl []; · mt_exact hRT
    mt_splitl []; · mt_exact hJI
    mt_splitl []; · mt_exact hRI
    mt_splitl []; · mt_exact hWI
    mt_exact hEr
  mt_start as ⟨#hMCtx', ⟨hWAdd4, ⟨hWWait4, ⟨hRPo0, ⟨hRMsg0, ⟨hDataM0, ⟨hSeen0, ⟨hGot0, ⟨hSInv0, ⟨hSaved, hRet'⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_intro %rbP %stk64P %hP hR hEx hStkP hJSentP hJClP
  obtain ⟨hspP, hx19P, hx23P, hstk64P⟩ := hP
  mt_apply (entails_cut hCtxU); mt_splitl []; · mt_exact hMCtx'
  mt_intro ⟨#hCode', ⟨#hRT', ⟨#hJI', ⟨#hRI', ⟨#hWI', #hEr'⟩⟩⟩⟩⟩
  -- Split 64B stack to 32B lo + 32B hi
  mt_apply (entails_cut (A := ptsToBytes (Extra := FanoutExtra) (sp1 - 64#64) (.own 1) stk64P)
    (B := iprop(ptsToBytes (sp1 - 64#64) (.own 1) (stk64P.take 32) ∗
                ptsToBytes (sp1 - 32#64) (.own 1) (stk64P.drop 32)))
    (by rw [ptsToBytes_split64_32 sp1 stk64P hstk64P]))
  mt_splitl [hStkP]; · mt_exact hStkP
  mt_intro ⟨_, hStk32⟩
  -- +0x100..+0x108: nop; adr x0, g_jobs; bl mt_chan_close
  mt_apply (wpStop_m_nop_adr (i := 64) (rd := .x0) (target := 0x1020820#64)
    (pc' := 0x10105f4#64 + 0x108#64) (rb := rbP) rfl rfl rfl rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode'
  mt_splitl []; · mt_exact hEr'
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  mt_apply (wpStop_m_bl (i := 66) (dest := 0x10104e8#64) (retAddr := 0x10105f4#64 + 0x10c#64)
    (rb := rbP.writeReg64 .x0 0x1020820#64) rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode'
  mt_splitl []; · mt_exact hEr'
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  let rbPret : MachineRegs := (rbP.writeReg64 .x0 0x1020820#64).writeReg64 .x30 (0x10105f4#64 + 0x10c#64)
  have hspPret : rbPret.sp = sp1 := by reg_proj [rbPret, hspP]
  mt_apply (rt.chan_close_spec (N_mu := N_jobs_mu) (N_seq := N_jobs_seq) (E := ⊤)
    (pc := 0x10104e8#64) (ch := 0x1020820#64) (buf := 0x1030878#64) (cap := 64)
    (UserGhost := jobsGhost γ 0x1020874#64 len nchunks)
    (P_in := iprop(ghostHalf γ.jSent nchunks ∗ ghostHalf γ.jClosed 0))
    (P_out := iprop(ghostHalf γ.jSent nchunks ∗ ghostHalf γ.jClosed 1))
    (F := iprop(emp))
    (rb := rbPret) (r := none) (stkBs := stk64P.drop 32)
    rfl (Namespace.sub_top _) (Namespace.sub_top _)
    (by rw [hspPret]; exact hsp1_16)
    (by reg_proj [rbPret]) (by simp [List.length_drop, hstk64P])
    (fun q cl => jobs_close_shift q cl))
  rw [hspPret]
  mt_splitl []; · mt_exact hRT'
  mt_splitl []; · mt_exact hJI'
  mt_splitl []; · mt_exact hEr'
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hStk32]; · mt_exact hStk32
  mt_splitl [hJSentP, hJClP]
  · mt_splitl [hJSentP]; · mt_exact hJSentP
    mt_exact hJClP
  mt_splitl []; · mt_frame
  mt_intro %rbC1 %hpcrC1 %stk32_1 %hstk32_1 hR hEx hStk32 _ _
  rw [show rbPret.x30 = 0x10105f4#64 + 0x10c#64 by reg_proj [rbPret]]
  have hspC1 : rbC1.sp = sp1 := by rw [hpcrC1.2.2.2.2.2.2.2.2.2.2.2.2]; exact hspPret
  have hx19C1 : rbC1.x19 = BitVec.ofNat 64 len := by rw [hpcrC1.1]; reg_proj [rbPret, hx19P]
  have hx23C1 : rbC1.x23 = BitVec.ofNat 64 nchunks := by rw [hpcrC1.2.2.2.2.1]; reg_proj [rbPret, hx23P]
  -- +0x10c..+0x114: nop; adr x0, g_wg; bl mt_wg_wait (mints `£ 1`)
  mt_apply (wpStop_m_nop_adr (i := 67) (rd := .x0) (target := 0x1020870#64)
    (pc' := 0x10105f4#64 + 0x114#64) (rb := rbC1) rfl rfl rfl rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode'
  mt_splitl []; · mt_exact hEr'
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  mt_apply (wpStop_m_bl_lc (i := 69) (dest := 0x10102fc#64) (retAddr := 0x10105f4#64 + 0x118#64)
    (rb := rbC1.writeReg64 .x0 0x1020870#64) rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode'
  mt_splitl []; · mt_exact hEr'
  mt_splitl [hR]; · mt_exact hR
  mt_intro hLc hR
  let rbC1ret : MachineRegs := (rbC1.writeReg64 .x0 0x1020870#64).writeReg64 .x30 (0x10105f4#64 + 0x118#64)
  mt_apply (rt.wg_wait_spec (N := N_wg) (E := ⊤) (pc := 0x10102fc#64) (wg := 0x1020870#64)
    (γ := γWg) (M := 4) (Q := workerPost γ nchunks)
    (rb := rbC1ret) rfl (Namespace.sub_top _) (by reg_proj [rbC1ret]))
  mt_splitl []; · mt_exact hRT'
  mt_splitl []; · mt_exact hWI'
  mt_splitl []; · mt_exact hEr'
  mt_splitl [hLc]; · mt_exact hLc
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hWAdd4]; · mt_exact hWAdd4
  mt_splitl [hWWait4]; · mt_exact hWWait4
  mt_intro %rbW1 %hpcrW1 hR _ hWPosts
  rw [show rbC1ret.x30 = 0x10105f4#64 + 0x118#64 by reg_proj [rbC1ret]]
  have hspW1 : rbW1.sp = sp1 := by rw [hpcrW1.2.2.2.2.2.2.2.2.2.2.2.2]; reg_proj [rbC1ret, hspC1]
  have hx19W1 : rbW1.x19 = BitVec.ofNat 64 len := by rw [hpcrW1.1]; reg_proj [rbC1ret, hx19C1]
  have hx23W1 : rbW1.x23 = BitVec.ofNat 64 nchunks := by rw [hpcrW1.2.2.2.2.1]; reg_proj [rbC1ret, hx23C1]
  -- Unpack `bigSepFin 4 (workerPost γ nchunks)`
  mt_apply (entails_cut (A := bigSepFin 4 (workerPost γ nchunks))
    (B := iprop(ghostHalf γ.w0 0 ∗ ghostHalf γ.w1 0 ∗ ghostHalf γ.w2 0 ∗ ghostHalf γ.w3 0 ∗
                monoNatLb γ.jPop nchunks))
    (by
      rw [bigSepFin_succ, bigSepFin_succ, bigSepFin_succ, bigSepFin_succ, bigSepFin_zero]
      simp only [workerPost_eq, FanoutHandle.workerGName]
      mt_start as ⟨⟨h0, #hL0⟩, ⟨⟨h1, #hL1⟩, ⟨⟨h2, #hL2⟩, ⟨⟨h3, #hL3⟩, _⟩⟩⟩⟩
      mt_splitl [h0]; · mt_exact h0
      mt_splitl [h1]; · mt_exact h1
      mt_splitl [h2]; · mt_exact h2
      mt_splitl [h3]; · mt_exact h3
      mt_exact hL0))
  mt_splitl [hWPosts]; · mt_exact hWPosts
  mt_intro ⟨hW0', ⟨hW1', ⟨hW2', ⟨hW3', #hLb⟩⟩⟩⟩
  -- +0x118..+0x124: nop; adr x20, g_results; mov x0, x20; bl mt_chan_close
  mt_apply (wpStop_m_nop_adr (i := 70) (rd := .x20) (target := 0x1020848#64)
    (pc' := 0x10105f4#64 + 0x120#64) (rb := rbW1) rfl rfl rfl rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode'
  mt_splitl []; · mt_exact hEr'
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  let rbW1a : MachineRegs := rbW1.writeReg64 .x20 0x1020848#64
  let rbW2 : MachineRegs := rbW1a.writeReg64 .x0 0x1020848#64
  mt_apply (wpStop_m_pure (i := 72) (pc' := 0x10105f4#64 + 0x124#64) (rb := rbW1a) (rb' := rbW2)
    rfl rfl (ev_mov_x0_x20 rfl (by reg_proj [rbW1a])))
  mt_splitl []; · mt_exact hCode'
  mt_splitl []; · mt_exact hEr'
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  mt_apply (wpStop_m_bl (i := 73) (dest := 0x10104e8#64) (retAddr := 0x10105f4#64 + 0x128#64)
    (rb := rbW2) rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode'
  mt_splitl []; · mt_exact hEr'
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  let rbW2ret : MachineRegs := rbW2.writeReg64 .x30 (0x10105f4#64 + 0x128#64)
  have hspW2ret : rbW2ret.sp = sp1 := by reg_proj [rbW2ret, rbW2, rbW1a, hspW1]
  mt_apply (rt.chan_close_spec (N_mu := N_res_mu) (N_seq := N_res_seq) (E := ⊤)
    (pc := 0x10104e8#64) (ch := 0x1020848#64) (buf := 0x1030e78#64) (cap := 64)
    (UserGhost := resGhost γ dataBytes len nchunks)
    (P_in := iprop(emp)) (P_out := iprop(emp)) (F := iprop(emp))
    (rb := rbW2ret) (r := none) (stkBs := stk32_1)
    rfl (Namespace.sub_top _) (Namespace.sub_top _)
    (by rw [hspW2ret]; exact hsp1_16)
    (by reg_proj [rbW2ret, rbW2]) hstk32_1 (fun q cl => res_close_shift q cl))
  rw [hspW2ret]
  mt_splitl []; · mt_exact hRT'
  mt_splitl []; · mt_exact hRI'
  mt_splitl []; · mt_exact hEr'
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hStk32]; · mt_exact hStk32
  mt_splitl []; · mt_frame
  mt_splitl []; · mt_frame
  mt_intro %rbC2 %hpcrC2 %stk32_2 %hstk32_2 hR hEx hStk32 _ _
  rw [show rbW2ret.x30 = 0x10105f4#64 + 0x128#64 by reg_proj [rbW2ret]]
  have hspC2 : rbC2.sp = sp1 := by rw [hpcrC2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hspW2ret
  have hx19C2 : rbC2.x19 = BitVec.ofNat 64 len := by rw [hpcrC2.1]; reg_proj [rbW2ret, rbW2, rbW1a, hx19W1]
  have hx20C2 : rbC2.x20 = 0x1020848#64 := by rw [hpcrC2.2.1]; reg_proj [rbW2ret, rbW2, rbW1a]
  have hx23C2 : rbC2.x23 = BitVec.ofNat 64 nchunks := by rw [hpcrC2.2.2.2.2.1]; reg_proj [rbW2ret, rbW2, rbW1a, hx23W1]
  mt_apply (c_main_recv_from_128 rt (γ := γ) (γWg := γWg) (retPc := retPc)
    (v25 := v25) (v24 := v24) (v23 := v23) (v22 := v22) (v21 := v21) (v20 := v20) (v19 := v19)
    (oldRes := oldRes)
    hlen_le hdlen hnchunks_le hnchunks_len hsp1_16
    hspC2 hx19C2 hx20C2 hx23C2 hstk32_2)
  mt_splitl []; · mt_exact hMCtx'
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hStk32]; · mt_exact hStk32
  mt_splitl [hRPo0]; · mt_exact hRPo0
  mt_splitl [hW0']; · mt_exact hW0'
  mt_splitl [hW1']; · mt_exact hW1'
  mt_splitl [hW2']; · mt_exact hW2'
  mt_splitl [hW3']; · mt_exact hW3'
  mt_splitl []; · mt_exact hLb
  mt_splitl [hRMsg0]; · mt_exact hRMsg0
  mt_splitl [hDataM0]; · mt_exact hDataM0
  mt_splitl [hSeen0]; · mt_exact hSeen0
  mt_splitl [hGot0]; · mt_exact hGot0
  mt_splitl [hSInv0]; · mt_exact hSInv0
  mt_splitl [hSaved]; · mt_exact hSaved
  mt_exact hRet'

/-! ## 4. Focused Stages for `c_main_spec` (`0x10105f4`) -/

private theorem c_main_carve_stack (sp0 sp1 : BitVec 64) (hsp1 : sp1 = sp0 - 0x60#64) :
    ptsToBytes (Extra := FanoutExtra) (sp0 - 160#64) (.own 1) (List.replicate 160 0#8) ⊢
      iprop(ptsToBytes (sp1 - 64#64) (.own 1) (List.replicate 64 0#8) ∗
            ptsToBytes sp1 (.own 1) (List.replicate 8 0#8) ∗
            ptsToBytes (sp1 + 8#64) (.own 1) (List.replicate 24 0#8) ∗
            ptsTo64 (sp1 + 0x20#64) (.own 1) 0#64 ∗
            ptsTo64 (sp1 + 0x28#64) (.own 1) 0#64 ∗
            ptsTo64 (sp1 + 0x30#64) (.own 1) 0#64 ∗
            ptsTo64 (sp1 + 0x38#64) (.own 1) 0#64 ∗
            ptsTo64 (sp1 + 0x40#64) (.own 1) 0#64 ∗
            ptsTo64 (sp1 + 0x48#64) (.own 1) 0#64 ∗
            ptsTo64 (sp1 + 0x50#64) (.own 1) 0#64 ∗
            ptsTo64 (sp1 + 0x58#64) (.own 1) 0#64) := by
  have h8 : List.replicate 8 (0#8 : BitVec 8) = leBytes64 0#64 := rfl
  have hsp_sub : sp0 - 160#64 = sp1 - 64#64 := by rw [hsp1]; bv_omega
  have hsp_add : sp1 - 64#64 + 64#64 = sp1 := by bv_omega
  have hlen : ∀ n : Nat, (List.replicate n (0#8 : BitVec 8)).length = n := fun _ => List.length_replicate
  rw [hsp_sub,
      ptsToBytes_split_at (sp1 - 64#64) (.own 1) (List.replicate 160 0#8) 64 (by rw [hlen]; omega) (by rw [hlen]; omega),
      hsp_add, List.take_replicate, List.drop_replicate,
      show min 64 160 = 64 from rfl, show 160 - 64 = 96 from rfl,
      ptsToBytes_split_at sp1 (.own 1) (List.replicate 96 0#8) 8 (by rw [hlen]; omega) (by rw [hlen]; omega),
      List.take_replicate, List.drop_replicate,
      show min 8 96 = 8 from rfl, show 96 - 8 = 88 from rfl,
      ptsToBytes_split_at (sp1 + 8#64) (.own 1) (List.replicate 88 0#8) 24 (by rw [hlen]; omega) (by rw [hlen]; omega),
      add_off_eq sp1 8#64 24#64 0x20#64 rfl, List.take_replicate, List.drop_replicate,
      show min 24 88 = 24 from rfl, show 88 - 24 = 64 from rfl,
      ptsToBytes_split_at (sp1 + 0x20#64) (.own 1) (List.replicate 64 0#8) 8 (by rw [hlen]; omega) (by rw [hlen]; omega),
      add_off_eq sp1 0x20#64 8#64 0x28#64 rfl, List.take_replicate, List.drop_replicate,
      show min 8 64 = 8 from rfl, show 64 - 8 = 56 from rfl,
      ptsToBytes_split_at (sp1 + 0x28#64) (.own 1) (List.replicate 56 0#8) 8 (by rw [hlen]; omega) (by rw [hlen]; omega),
      add_off_eq sp1 0x28#64 8#64 0x30#64 rfl, List.take_replicate, List.drop_replicate,
      show min 8 56 = 8 from rfl, show 56 - 8 = 48 from rfl,
      ptsToBytes_split_at (sp1 + 0x30#64) (.own 1) (List.replicate 48 0#8) 8 (by rw [hlen]; omega) (by rw [hlen]; omega),
      add_off_eq sp1 0x30#64 8#64 0x38#64 rfl, List.take_replicate, List.drop_replicate,
      show min 8 48 = 8 from rfl, show 48 - 8 = 40 from rfl,
      ptsToBytes_split_at (sp1 + 0x38#64) (.own 1) (List.replicate 40 0#8) 8 (by rw [hlen]; omega) (by rw [hlen]; omega),
      add_off_eq sp1 0x38#64 8#64 0x40#64 rfl, List.take_replicate, List.drop_replicate,
      show min 8 40 = 8 from rfl, show 40 - 8 = 32 from rfl,
      ptsToBytes_split_at (sp1 + 0x40#64) (.own 1) (List.replicate 32 0#8) 8 (by rw [hlen]; omega) (by rw [hlen]; omega),
      add_off_eq sp1 0x40#64 8#64 0x48#64 rfl, List.take_replicate, List.drop_replicate,
      show min 8 32 = 8 from rfl, show 32 - 8 = 24 from rfl,
      ptsToBytes_split_at (sp1 + 0x48#64) (.own 1) (List.replicate 24 0#8) 8 (by rw [hlen]; omega) (by rw [hlen]; omega),
      add_off_eq sp1 0x48#64 8#64 0x50#64 rfl, List.take_replicate, List.drop_replicate,
      show min 8 24 = 8 from rfl, show 24 - 8 = 16 from rfl,
      ptsToBytes_split_at (sp1 + 0x50#64) (.own 1) (List.replicate 16 0#8) 8 (by rw [hlen]; omega) (by rw [hlen]; omega),
      add_off_eq sp1 0x50#64 8#64 0x58#64 rfl, List.take_replicate, List.drop_replicate,
      show min 8 16 = 8 from rfl, show 16 - 8 = 8 from rfl, h8]
  simp only [ptsToBytes_leBytes64_eq]
  exact BIBase.Entails.rfl

private theorem c_main_split_worker_stacks :
    ptsToBytes (Extra := FanoutExtra) 0x1031480#64 (.own 1) (List.replicate 32768 0#8) ⊢
      iprop(ptsToBytes (0x1031480#64 + BitVec.ofNat 64 (0 * 8192)) (.own 1) (List.replicate 8192 0#8) ∗
            ptsToBytes (0x1031480#64 + BitVec.ofNat 64 (1 * 8192)) (.own 1) (List.replicate 8192 0#8) ∗
            ptsToBytes (0x1031480#64 + BitVec.ofNat 64 (2 * 8192)) (.own 1) (List.replicate 8192 0#8) ∗
            ptsToBytes (0x1031480#64 + BitVec.ofNat 64 (3 * 8192)) (.own 1) (List.replicate 8192 0#8)) := by
  have hlen : ∀ n : Nat, (List.replicate n (0#8 : BitVec 8)).length = n := fun _ => List.length_replicate
  rw [ptsToBytes_split_at 0x1031480#64 (.own 1) (List.replicate 32768 0#8) 8192 (by rw [hlen]; omega) (by rw [hlen]; omega),
      List.take_replicate, List.drop_replicate,
      show min 8192 32768 = 8192 from rfl, show 32768 - 8192 = 24576 from rfl,
      ptsToBytes_split_at (0x1031480#64 + 8192#64) (.own 1) (List.replicate 24576 0#8) 8192 (by rw [hlen]; omega) (by rw [hlen]; omega),
      List.take_replicate, List.drop_replicate,
      show min 8192 24576 = 8192 from rfl, show 24576 - 8192 = 16384 from rfl,
      ptsToBytes_split_at (0x1031480#64 + 8192#64 + 8192#64) (.own 1) (List.replicate 16384 0#8) 8192 (by rw [hlen]; omega) (by rw [hlen]; omega),
      List.take_replicate, List.drop_replicate,
      show min 8192 16384 = 8192 from rfl, show 16384 - 8192 = 8192 from rfl,
      show (0x1031480#64 : BitVec 64) + BitVec.ofNat 64 (0 * 8192) = 0x1031480#64 from rfl,
      show (0x1031480#64 : BitVec 64) + BitVec.ofNat 64 (1 * 8192) = 0x1031480#64 + 8192#64 from rfl,
      show (0x1031480#64 : BitVec 64) + BitVec.ofNat 64 (2 * 8192) = 0x1031480#64 + 8192#64 + 8192#64 from rfl,
      show (0x1031480#64 : BitVec 64) + BitVec.ofNat 64 (3 * 8192) = 0x1031480#64 + 8192#64 + 8192#64 + 8192#64 from rfl]

private theorem c_main_dispatch_from_a4
    {stop : MtState → List Arm64.Effect → Prop}
    {γ : FanoutHandle} {γWg : rt.WgHandle}
    {dataBytes : List (BitVec 8)} {len nchunks : Nat}
    {sp1 retPc v25 v24 v23 v22 v21 v20 v19 : BitVec 64} {oldRes : MtMsg}
    {rbS4 : MachineRegs}
    (hlen_le : len ≤ 65536) (hdlen : dataBytes.length = 65536)
    (hnchunks_def : nchunks = (len + 1023) / 1024)
    (hnchunks_le : nchunks ≤ 64) (hnchunks_len : ∀ i, i < nchunks → i * 1024 < len)
    (hsp1_16 : sp1.toNat % 16 = 0)
    (hspS4 : rbS4.sp = sp1) (hx19S4 : rbS4.x19 = BitVec.ofNat 64 len) :
    iprop(MainCtx rt γ γWg dataBytes len nchunks ∗
          regsOwnAt mainTid rbS4 ∗ exclMonAt mainTid none ∗
          ptsToBytes (sp1 - 64#64) (.own 1) (List.replicate 64 0#8) ∗
          ghostHalf γ.jSent 0 ∗ ghostHalf γ.jClosed 0 ∗
          bigSepFin nchunks (fun j => setElem γ.tok j.val) ∗
          rt.WgAdder γWg 4 ∗ rt.WgWaiter γWg ∗
          ghostHalf γ.rPop 0 ∗
          ptsToMsg (sp1 + 8#64) (.own 1) oldRes ∗
          ptsToBytes 0x1020874#64 (.own (Qp.half 1)) dataBytes ∗
          ptsToBytes 0x1039480#64 (.own 1) (List.replicate 64 0#8) ∗
          ptsToBytes 0x10394c0#64 (.own 1) (List.replicate 256 0#8) ∗
          SavedRegs sp1 retPc v25 v24 v23 v22 v21 v20 v19 ∗
          (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗
            wpStop Program.pureMem stop mainTid ⊤ retPc)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ (0x10105f4#64 + 0xa4#64) := by
  have hCtxU : MainCtx rt γ γWg dataBytes len nchunks ⊢
      iprop(codeWords (Extra := FanoutExtra) 0x10105f4#64 mainWords ∗ erasedTrace) := by
    unfold MainCtx; rw [fanoutCtx_eq]
    mt_start as ⟨#hM, ⟨#u1, ⟨#u2, ⟨#u3, ⟨#u4, ⟨#u5, ⟨#u6, #hEr⟩⟩⟩⟩⟩⟩⟩
    mt_splitl []; · mt_exact hM
    mt_exact hEr
  mt_start as ⟨#hMCtx, ⟨hR, ⟨hEx, ⟨hStk64, ⟨hJSent, ⟨hJCl, ⟨hToks, ⟨hWgAdd, ⟨hWgWait, ⟨hRPo, ⟨hResMsg, ⟨hDataM, ⟨hGSeen, ⟨hGGot, ⟨hSaved, hRet⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut hCtxU); mt_splitl []; · mt_exact hMCtx
  mt_intro ⟨#hCode, #hEr⟩
  -- +0xa4: add x8, x19, #0x3ff
  let rbA1 : MachineRegs := rbS4.writeReg64 .x8 (BitVec.ofNat 64 len + 0x3ff#64)
  mt_apply (wpStop_m_pure (i := 41) (pc' := 0x10105f4#64 + 0xa8#64) (rb := rbS4) (rb' := rbA1)
    rfl rfl (evalPure_addImm64 .x19 0x3ff#12 false (by decide) rfl (by reg_proj [hx19S4]) rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0xa8: lsr x23, x8, #10
  let rbA2 : MachineRegs := rbA1.writeReg64 .x23 (BitVec.ofNat 64 nchunks)
  mt_apply (wpStop_m_pure (i := 42) (pc' := 0x10105f4#64 + 0xac#64) (rb := rbA1) (rb' := rbA2)
    rfl rfl (evalPure_lsr64 .x8 10 (a := BitVec.ofNat 64 len + 1023#64)
      (by decide) (by decide) rfl (by reg_proj [rbA1])
      (by rw [hnchunks_def]; exact nchunks_lsr10 len hlen_le)))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- Prepare `g_got` u32 array + `seenResInv` + continuation at `+0x100`
  have hSeenInit : iprop(ptsToBytes (Extra := FanoutExtra) 0x1039480#64 (.own 1) (List.replicate 64 0#8) ∗
      ptsToBytes 0x10394c0#64 (.own 1) (List.replicate 256 0#8)) ⊢
      iprop(ptsToBytes 0x1039480#64 (.own 1) (List.replicate 64 0#8) ∗
            ptsToU32s 0x10394c0#64 (.own 1) (List.replicate 64 0#32) ∗
            seenResInv γ.tok dataBytes len nchunks (List.replicate 64 0#8) (List.replicate 64 0#32)) := by
    rw [ptsToU32s_of_ptsToBytes_zero 0x10394c0#64 (.own 1) 64]
    mt_start as ⟨hS, hG⟩
    mt_splitl [hS]; · mt_exact hS
    mt_splitl [hG]; · mt_exact hG
    mt_apply (seenResInv_init γ.tok dataBytes len nchunks); mt_frame
  mt_apply (entails_cut hSeenInit)
  mt_splitl [hGSeen, hGGot]
  · mt_splitl [hGSeen]; · mt_exact hGSeen
    mt_exact hGGot
  mt_intro ⟨hGSeen, ⟨hGGotU, hSeenInv0⟩⟩
  mt_apply (entails_cut (c_main_after_send rt (stop := stop) (γ := γ) (γWg := γWg)
    (dataBytes := dataBytes) (len := len) (nchunks := nchunks) (sp1 := sp1) (retPc := retPc)
    (v25 := v25) (v24 := v24) (v23 := v23) (v22 := v22)
    (v21 := v21) (v20 := v20) (v19 := v19) (oldRes := oldRes)
    hlen_le hdlen hnchunks_le hnchunks_len hsp1_16))
  mt_splitl [hWgAdd, hWgWait, hRPo, hResMsg, hDataM, hGSeen, hGGotU, hSeenInv0, hSaved, hRet]
  · mt_splitl []; · mt_exact hMCtx
    mt_splitl [hWgAdd]; · mt_exact hWgAdd
    mt_splitl [hWgWait]; · mt_exact hWgWait
    mt_splitl [hRPo]; · mt_exact hRPo
    mt_splitl [hResMsg]; · mt_exact hResMsg
    mt_splitl [hDataM]; · mt_exact hDataM
    mt_splitl [hGSeen]; · mt_exact hGSeen
    mt_splitl [hGGotU]; · mt_exact hGGotU
    mt_splitl [hSeenInv0]; · mt_exact hSeenInv0
    mt_splitl [hSaved]; · mt_exact hSaved
    mt_exact hRet
  mt_intro hCont100
  -- Branch +0xac: cbz x23, +0x100
  by_cases hnc0 : nchunks = 0
  · mt_apply (wpStop_m_pure (i := 43) (pc' := 0x10105f4#64 + 0x100#64) (rb := rbA2) (rb' := rbA2)
      rfl rfl (ev_cbz_x23_54 (v := 0#64) true
        (by reg_proj [rbA2, hnc0]) rfl rfl))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    mt_apply (entails_cut (A := ghostHalf (Extra := FanoutExtra) γ.jSent 0)
      (B := ghostHalf γ.jSent nchunks) (by rw [hnc0]))
    mt_splitl [hJSent]; · mt_exact hJSent
    mt_intro hJSent
    have hspA2 : rbA2.sp = sp1 := by reg_proj [rbA2, rbA1, hspS4]
    have hx19A2 : rbA2.x19 = BitVec.ofNat 64 len := by reg_proj [rbA2, rbA1, hx19S4]
    have hx23A2 : rbA2.x23 = BitVec.ofNat 64 nchunks := by reg_proj [rbA2]
    mt_apply (intro_pure_hyp (Extra := FanoutExtra)
      (⟨hspA2, hx19A2, hx23A2, List.length_replicate⟩ :
        rbA2.sp = sp1 ∧ rbA2.x19 = BitVec.ofNat 64 len ∧
        rbA2.x23 = BitVec.ofNat 64 nchunks ∧ (List.replicate 64 (0#8 : BitVec 8)).length = 64))
    mt_intro hPA2
    mt_specialize hCont100 with %rbA2 %(List.replicate 64 0#8) hPA2 hR hEx hStk64 hJSent hJCl
    mt_exact hCont100
  · have hnc_pos : 1 ≤ nchunks := by omega
    have hnc_ne : (BitVec.ofNat 64 nchunks == 0#64) = false := by
      apply beq_false_of_ne
      intro h; have := congrArg BitVec.toNat h
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nchunks < 2 ^ 64)] at this
      omega
    mt_apply (wpStop_m_pure (i := 43) (pc' := 0x10105f4#64 + 0xb0#64) (rb := rbA2) (rb' := rbA2)
      rfl rfl (ev_cbz_x23_54 false (by reg_proj [rbA2]) hnc_ne rfl))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    -- +0xb0..+0xc8: x24 := 0, x20 := 0, x25 := 1024, x21 := g_data, x22 := g_jobs
    let rbB1 : MachineRegs := rbA2.writeReg64 .x24 0#64
    mt_apply (wpStop_m_pure (i := 44) (pc' := 0x10105f4#64 + 0xb4#64) (rb := rbA2) (rb' := rbB1)
      rfl rfl (evalPure_mov64 .xzr (by decide) rfl rfl))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    let rbB2 : MachineRegs := rbB1.writeReg64 .x20 0#64
    mt_apply (wpStop_m_pure (i := 45) (pc' := 0x10105f4#64 + 0xb8#64) (rb := rbB1) (rb' := rbB2)
      rfl rfl (evalPure_mov64 .xzr (by decide) rfl rfl))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    let rbB3 : MachineRegs := rbB2.writeReg64 .x25 1024#64
    mt_apply (wpStop_m_pure (i := 46) (pc' := 0x10105f4#64 + 0xbc#64) (rb := rbB2) (rb' := rbB3)
      rfl rfl (evalPure_movz32 0x400#16 0 (by decide) rfl rfl))
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    mt_apply (wpStop_m_nop_adr (i := 47) (rd := .x21) (target := 0x1020874#64)
      (pc' := 0x10105f4#64 + 0xc4#64) (rb := rbB3) rfl rfl rfl rfl rfl (by decide) rfl rfl)
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    let rbB3a : MachineRegs := rbB3.writeReg64 .x21 0x1020874#64
    mt_apply (wpStop_m_nop_adr (i := 49) (rd := .x22) (target := 0x1020820#64)
      (pc' := 0x10105f4#64 + 0xcc#64) (rb := rbB3a) rfl rfl rfl rfl rfl (by decide) rfl rfl)
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    let rbB4 : MachineRegs := rbB3a.writeReg64 .x22 0x1020820#64
    have hspB4 : rbB4.sp = sp1 := by reg_proj [rbB4, rbB3a, rbB3, rbB2, rbB1, rbA2, rbA1, hspS4]
    have hx19B4 : rbB4.x19 = BitVec.ofNat 64 len := by reg_proj [rbB4, rbB3a, rbB3, rbB2, rbB1, rbA2, rbA1, hx19S4]
    have hx20B4 : rbB4.x20 = BitVec.ofNat 64 0 := by reg_proj [rbB4, rbB3a, rbB3, rbB2]
    have hx21B4 : rbB4.x21 = 0x1020874#64 + BitVec.ofNat 64 (0 * 1024) := by reg_proj [rbB4, rbB3a]; rfl
    have hx22B4 : rbB4.x22 = 0x1020820#64 := by reg_proj [rbB4]
    have hx23B4 : rbB4.x23 = BitVec.ofNat 64 nchunks := by reg_proj [rbB4, rbB3a, rbB3, rbB2, rbB1, rbA2]
    have hx24B4 : rbB4.x24 = 0#64 - BitVec.ofNat 64 (0 * 1024) := by reg_proj [rbB4, rbB3a, rbB3, rbB2, rbB1]; rfl
    have hx25B4 : rbB4.x25 = BitVec.ofNat 64 ((0 + 1) * 1024) := by reg_proj [rbB4, rbB3a, rbB3]
    mt_apply (c_main_send_loop rt (stop := stop) (γ := γ) (γWg := γWg) (dataBytes := dataBytes)
      (len := len) (nchunks := nchunks) (sp1 := sp1) hlen_le hnchunks_le hnchunks_len hsp1_16
      nchunks 0 hnc_pos (by omega) rbB4 none (List.replicate 64 0#8)
      hspB4 hx19B4 hx20B4 hx21B4 hx22B4 hx23B4 hx24B4 hx25B4 List.length_replicate)
    have hTok0 : bigSepFin nchunks (fun j : Fin nchunks => setElem (Extra := FanoutExtra) γ.tok (0 + j.val)) =
        bigSepFin nchunks (fun j : Fin nchunks => setElem (Extra := FanoutExtra) γ.tok j.val) := by
      simp only [Nat.zero_add]
    rw [hTok0]
    mt_splitl []; · mt_exact hMCtx
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hStk64]; · mt_exact hStk64
    mt_splitl [hJSent]; · mt_exact hJSent
    mt_splitl [hJCl]; · mt_exact hJCl
    mt_splitl [hToks]; · mt_exact hToks
    mt_exact hCont100

private theorem c_main_spawn_from_68
    {stop : MtState → List Arm64.Effect → Prop}
    {γ : FanoutHandle} {γWg : rt.WgHandle}
    {dataBytes : List (BitVec 8)} {len nchunks : Nat}
    {sp1 retPc v25 v24 v23 v22 v21 v20 v19 : BitVec 64} {oldRes : MtMsg}
    {rb7 : MachineRegs}
    (hlen_le : len ≤ 65536) (hdlen : dataBytes.length = 65536)
    (hnchunks_def : nchunks = (len + 1023) / 1024)
    (hnchunks_le : nchunks ≤ 64) (hnchunks_len : ∀ i, i < nchunks → i * 1024 < len)
    (hsp1_16 : sp1.toNat % 16 = 0)
    (hsp7 : rb7.sp = sp1) (hx19_7 : rb7.x19 = BitVec.ofNat 64 len)
    (hx20_7 : rb7.x20 = 0x1020870#64) :
    iprop(MainCtx rt γ γWg dataBytes len nchunks ∗
          singleThread (.own 1) ∗
          regsOwnAt mainTid rb7 ∗ exclMonAt mainTid none ∗
          tpidrOwnAt mainTid .discard 0#64 ∗
          ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
          ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
          ptsToBytes (sp1 - 64#64) (.own 1) (List.replicate 64 0#8) ∗
          ptsToMsg (sp1 + 8#64) (.own 1) oldRes ∗
          ptsToBytes 0x1020874#64 (.own 1) dataBytes ∗
          ptsToBytes 0x1031480#64 (.own 1) (List.replicate 32768 0#8) ∗
          ptsToBytes 0x1039480#64 (.own 1) (List.replicate 64 0#8) ∗
          ptsToBytes 0x10394c0#64 (.own 1) (List.replicate 256 0#8) ∗
          ghostHalf γ.jSent 0 ∗ ghostHalf γ.jClosed 0 ∗ ghostHalf γ.rPop 0 ∗
          ghostHalf γ.w0 0 ∗ ghostHalf γ.w1 0 ∗ ghostHalf γ.w2 0 ∗ ghostHalf γ.w3 0 ∗
          bigSepFin nchunks (fun j => setElem γ.tok j.val) ∗
          rt.WgAdder γWg 0 ∗ rt.WgWaiter γWg ∗
          SavedRegs sp1 retPc v25 v24 v23 v22 v21 v20 v19 ∗
          (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗
            wpStop Program.pureMem stop mainTid ⊤ retPc)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ (0x10105f4#64 + 0x68#64) := by
  have hCtxU : MainCtx rt γ γWg dataBytes len nchunks ⊢
      iprop(codeWords (Extra := FanoutExtra) 0x10105f4#64 mainWords ∗ erasedTrace) := by
    unfold MainCtx; rw [fanoutCtx_eq]
    mt_start as ⟨#hM, ⟨#u1, ⟨#u2, ⟨#u3, ⟨#u4, ⟨#u5, ⟨#u6, #hEr⟩⟩⟩⟩⟩⟩⟩
    mt_splitl []; · mt_exact hM
    mt_exact hEr
  mt_start as ⟨#hMCtx, ⟨hSingle, ⟨hR, ⟨hEx, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hStk64, ⟨hResMsg, ⟨hGData, ⟨hGStacks, ⟨hGSeen, ⟨hGGot, ⟨hJSent, ⟨hJCl, ⟨hRPo, ⟨hW0, ⟨hW1, ⟨hW2, ⟨hW3, ⟨hToks, ⟨hWgAdd, ⟨hWgWait, ⟨hSaved, hRet⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut hCtxU); mt_splitl []; · mt_exact hMCtx
  mt_intro ⟨#hCode, #hEr⟩
  -- Split `g_data` into 1/2 for main + 4 × 1/8 for workers
  mt_apply (entails_cut (ptsToBytes_split_main_workers (Extra := FanoutExtra) 0x1020874#64 dataBytes))
  mt_splitl [hGData]; · mt_exact hGData
  mt_intro ⟨hDataM, ⟨hDataW0, ⟨hDataW1, ⟨hDataW2, hDataW3⟩⟩⟩⟩
  -- Split `g_stacks` (32768B) into 4 × 8192B worker stacks
  mt_apply (entails_cut c_main_split_worker_stacks)
  mt_splitl [hGStacks]; · mt_exact hGStacks
  mt_intro ⟨hStkW0, ⟨hStkW1, ⟨hStkW2, hStkW3⟩⟩⟩
  -- +0x68..+0x6c: adrp+add x21, g_stacks + 8192
  mt_apply (wpStop_m_adrp_add (i := 26) (rd := .x21) (target := 0x1031480#64 + 8192#64)
    (imm1 := 0x480#12) (pc' := 0x10105f4#64 + 0x70#64) (rb := rb7)
    rfl rfl rfl rfl rfl (by decide) (by decide) rfl rfl (by reg_proj []) rfl rfl)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x70: mov w23, #4
  let rb7a : MachineRegs := rb7.writeReg64 .x21 (0x1031480#64 + 8192#64)
  let rb8 : MachineRegs := rb7a.writeReg64 .x23 4#64
  mt_apply (wpStop_m_pure (i := 28) (pc' := 0x10105f4#64 + 0x74#64) (rb := rb7a) (rb' := rb8)
    rfl rfl (evalPure_movz32 4#16 0 (by decide) rfl rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x74..+0x78: nop; adr x22, worker_fn
  mt_apply (wpStop_m_nop_adr (i := 29) (rd := .x22) (target := 0x1010578#64)
    (pc' := 0x10105f4#64 + 0x7c#64) (rb := rb8) rfl rfl rfl rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- Spawn 4 workers (w = 0, 1, 2, 3)
  let rbS0 : MachineRegs := rb8.writeReg64 .x22 0x1010578#64
  mt_apply (entails_cut (A := singleThread (Extra := FanoutExtra) (.own 1))
    (B := iprop(singleThread (.own 1) ∨ multiThreaded)) or_intro_l)
  mt_splitl [hSingle]; · mt_exact hSingle
  mt_intro hTh0
  mt_apply (c_main_spawn_iter rt (stop := stop) (γ := γ) (γWg := γWg) (dataBytes := dataBytes)
    (len := len) (nchunks := nchunks) (dqW := .own (Qp.half (Qp.half (Qp.half 1)))) ⟨0, by decide⟩
    (rb := rbS0) (r := none) (stkBs := List.replicate 8192 0#8)
    hlen_le hdlen hnchunks_le hnchunks_len
    (by reg_proj [rbS0, rb8, rb7a, hx20_7]) (by reg_proj [rbS0, rb8, rb7a])
    (by reg_proj [rbS0]) (by reg_proj [rbS0, rb8]) List.length_replicate)
  mt_splitl []; · mt_exact hMCtx
  mt_splitl [hTh0]; · mt_exact hTh0
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hTp]; · mt_exact hTp
  mt_splitl [hSas]; · mt_exact hSas
  mt_splitl [hSm]; · mt_exact hSm
  mt_splitl [hWgAdd]; · mt_exact hWgAdd
  mt_splitl [hStkW0]; · mt_exact hStkW0
  mt_splitl [hDataW0]; · mt_exact hDataW0
  mt_splitl [hW0]; · mt_exact hW0
  mt_intro %rbS1 %hPS1 #hMT hR hEx hTp hSas hSm hWgAdd
  mt_apply (entails_cut (A := multiThreaded (Extra := FanoutExtra))
    (B := iprop(singleThread (.own 1) ∨ multiThreaded)) or_intro_r)
  mt_splitl []; · mt_exact hMT
  mt_intro hTh1
  mt_apply (c_main_spawn_iter rt (stop := stop) (γ := γ) (γWg := γWg) (dataBytes := dataBytes)
    (len := len) (nchunks := nchunks) (dqW := .own (Qp.half (Qp.half (Qp.half 1)))) ⟨1, by decide⟩
    (rb := rbS1) (r := none) (stkBs := List.replicate 8192 0#8)
    hlen_le hdlen hnchunks_le hnchunks_len hPS1.2.2.1 hPS1.2.2.2.1 hPS1.2.2.2.2.1 hPS1.2.2.2.2.2 List.length_replicate)
  mt_splitl []; · mt_exact hMCtx
  mt_splitl [hTh1]; · mt_exact hTh1
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hTp]; · mt_exact hTp
  mt_splitl [hSas]; · mt_exact hSas
  mt_splitl [hSm]; · mt_exact hSm
  mt_splitl [hWgAdd]; · mt_exact hWgAdd
  mt_splitl [hStkW1]; · mt_exact hStkW1
  mt_splitl [hDataW1]; · mt_exact hDataW1
  mt_splitl [hW1]; · mt_exact hW1
  mt_intro %rbS2 %hPS2 #hMT2 hR hEx hTp hSas hSm hWgAdd
  mt_apply (entails_cut (A := multiThreaded (Extra := FanoutExtra))
    (B := iprop(singleThread (.own 1) ∨ multiThreaded)) or_intro_r)
  mt_splitl []; · mt_exact hMT
  mt_intro hTh2
  mt_apply (c_main_spawn_iter rt (stop := stop) (γ := γ) (γWg := γWg) (dataBytes := dataBytes)
    (len := len) (nchunks := nchunks) (dqW := .own (Qp.half (Qp.half (Qp.half 1)))) ⟨2, by decide⟩
    (rb := rbS2) (r := none) (stkBs := List.replicate 8192 0#8)
    hlen_le hdlen hnchunks_le hnchunks_len hPS2.2.2.1 hPS2.2.2.2.1 hPS2.2.2.2.2.1 hPS2.2.2.2.2.2 List.length_replicate)
  mt_splitl []; · mt_exact hMCtx
  mt_splitl [hTh2]; · mt_exact hTh2
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hTp]; · mt_exact hTp
  mt_splitl [hSas]; · mt_exact hSas
  mt_splitl [hSm]; · mt_exact hSm
  mt_splitl [hWgAdd]; · mt_exact hWgAdd
  mt_splitl [hStkW2]; · mt_exact hStkW2
  mt_splitl [hDataW2]; · mt_exact hDataW2
  mt_splitl [hW2]; · mt_exact hW2
  mt_intro %rbS3 %hPS3 #hMT3 hR hEx hTp hSas hSm hWgAdd
  mt_apply (entails_cut (A := multiThreaded (Extra := FanoutExtra))
    (B := iprop(singleThread (.own 1) ∨ multiThreaded)) or_intro_r)
  mt_splitl []; · mt_exact hMT
  mt_intro hTh3
  mt_apply (c_main_spawn_iter rt (stop := stop) (γ := γ) (γWg := γWg) (dataBytes := dataBytes)
    (len := len) (nchunks := nchunks) (dqW := .own (Qp.half (Qp.half (Qp.half 1)))) ⟨3, by decide⟩
    (rb := rbS3) (r := none) (stkBs := List.replicate 8192 0#8)
    hlen_le hdlen hnchunks_le hnchunks_len hPS3.2.2.1 hPS3.2.2.2.1 hPS3.2.2.2.2.1 hPS3.2.2.2.2.2 List.length_replicate)
  mt_splitl []; · mt_exact hMCtx
  mt_splitl [hTh3]; · mt_exact hTh3
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hTp]; · mt_exact hTp
  mt_splitl [hSas]; · mt_exact hSas
  mt_splitl [hSm]; · mt_exact hSm
  mt_splitl [hWgAdd]; · mt_exact hWgAdd
  mt_splitl [hStkW3]; · mt_exact hStkW3
  mt_splitl [hDataW3]; · mt_exact hDataW3
  mt_splitl [hW3]; · mt_exact hW3
  mt_intro %rbS4 %hPS4 #hMT4 hR hEx _ _ _ hWgAdd
  have hspS4 : rbS4.sp = sp1 := by
    rw [hPS4.1, hPS3.1, hPS2.1, hPS1.1]; reg_proj [rbS0, rb8, rb7a, hsp7]
  have hx19S4 : rbS4.x19 = BitVec.ofNat 64 len := by
    rw [hPS4.2.1, hPS3.2.1, hPS2.2.1, hPS1.2.1]; reg_proj [rbS0, rb8, rb7a, hx19_7]
  mt_apply (c_main_dispatch_from_a4 rt (γ := γ) (γWg := γWg) (retPc := retPc)
    (v25 := v25) (v24 := v24) (v23 := v23) (v22 := v22) (v21 := v21) (v20 := v20) (v19 := v19)
    (oldRes := oldRes)
    hlen_le hdlen hnchunks_def hnchunks_le hnchunks_len
    hsp1_16 hspS4 hx19S4)
  mt_splitl []; · mt_exact hMCtx
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hStk64]; · mt_exact hStk64
  mt_splitl [hJSent]; · mt_exact hJSent
  mt_splitl [hJCl]; · mt_exact hJCl
  mt_splitl [hToks]; · mt_exact hToks
  mt_splitl [hWgAdd]; · mt_exact hWgAdd
  mt_splitl [hWgWait]; · mt_exact hWgWait
  mt_splitl [hRPo]; · mt_exact hRPo
  mt_splitl [hResMsg]; · mt_exact hResMsg
  mt_splitl [hDataM]; · mt_exact hDataM
  mt_splitl [hGSeen]; · mt_exact hGSeen
  mt_splitl [hGGot]; · mt_exact hGGot
  mt_splitl [hSaved]; · mt_exact hSaved
  mt_exact hRet

private theorem c_main_init_from_24
    {stop : MtState → List Arm64.Effect → Prop}
    {dataBytes : List (BitVec 8)} {len : Nat}
    {sp1 retPc v25 v24 v23 v22 v21 v20 v19 : BitVec 64} {oldRes : MtMsg}
    {rb3 : MachineRegs}
    (hlen_le : len ≤ 65536) (hdlen : dataBytes.length = 65536)
    (hsp1_16 : sp1.toNat % 16 = 0)
    (hsp3 : rb3.sp = sp1) (hx0_3 : rb3.x0 = BitVec.ofNat 64 len) :
    iprop(workerCode ∗ codeWords (Extra := FanoutExtra) 0x10105f4#64 mainWords ∗
          rt.RuntimeCode ∗ erasedTrace ∗
          singleThread (.own 1) ∗
          regsOwnAt mainTid rb3 ∗ exclMonAt mainTid none ∗
          tpidrOwnAt mainTid .discard 0#64 ∗
          ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
          ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
          ptsToBytes (sp1 - 64#64) (.own 1) (List.replicate 64 0#8) ∗
          ptsToMsg (sp1 + 8#64) (.own 1) oldRes ∗
          ptsToBytes 0x1020820#64 (.own 1) (List.replicate 40 0#8) ∗
          ptsToBytes 0x1020848#64 (.own 1) (List.replicate 40 0#8) ∗
          ptsToBytes 0x1020870#64 (.own 1) (List.replicate 4 0#8) ∗
          ptsToBytes 0x1020874#64 (.own 1) dataBytes ∗
          ptsToBytes 0x1030878#64 (.own 1) (List.replicate 1536 0#8) ∗
          ptsToBytes 0x1030e78#64 (.own 1) (List.replicate 1536 0#8) ∗
          ptsToBytes 0x1031480#64 (.own 1) (List.replicate 32768 0#8) ∗
          ptsToBytes 0x1039480#64 (.own 1) (List.replicate 64 0#8) ∗
          ptsToBytes 0x10394c0#64 (.own 1) (List.replicate 256 0#8) ∗
          SavedRegs sp1 retPc v25 v24 v23 v22 v21 v20 v19 ∗
          (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗
            wpStop Program.pureMem stop mainTid ⊤ retPc)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ (0x10105f4#64 + 0x24#64) := by
  let nchunks : Nat := (len + 1023) / 1024
  have hnchunks_le : nchunks ≤ 64 := nchunks_le_64 len hlen_le
  have hnchunks_len : ∀ i, i < nchunks → i * 1024 < len := fun i hi => chunk_lt_len len i hi
  mt_start as ⟨#hWCode, ⟨#hCode, ⟨#hRT, ⟨#hEr, ⟨hSingle, ⟨hR, ⟨hEx, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hStk64, ⟨hResMsg, ⟨hGJobs, ⟨hGRes, ⟨hGWg, ⟨hGData, ⟨hGJBuf, ⟨hGRBuf, ⟨hGStacks, ⟨hGSeen, ⟨hGGot, ⟨hSaved, hRet⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- +0x24: mov x19, x0
  let rb4 : MachineRegs := rb3.writeReg64 .x19 (BitVec.ofNat 64 len)
  mt_apply (wpStop_m_pure (i := 9) (pc' := 0x10105f4#64 + 0x28#64) (rb := rb3) (rb' := rb4)
    rfl rfl (evalPure_mov64 .x0 (by decide) rfl (by reg_proj [hx0_3])))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x28..+0x3c: mt_chan_init(&g_jobs, g_jobs_buf, 64)
  mt_apply (wpStop_m_nop_adr (i := 10) (rd := .x0) (target := 0x1020820#64)
    (pc' := 0x10105f4#64 + 0x30#64) (rb := rb4) rfl rfl rfl rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  let rb4a : MachineRegs := rb4.writeReg64 .x0 0x1020820#64
  mt_apply (wpStop_m_nop_adr (i := 12) (rd := .x1) (target := 0x1030878#64)
    (pc' := 0x10105f4#64 + 0x38#64) (rb := rb4a) rfl rfl rfl rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  let rb4b : MachineRegs := rb4a.writeReg64 .x1 0x1030878#64
  let rb5 : MachineRegs := rb4b.writeReg64 .x2 64#64
  mt_apply (wpStop_m_pure (i := 14) (pc' := 0x10105f4#64 + 0x3c#64) (rb := rb4b) (rb' := rb5)
    rfl rfl (ev_mov_x2_64 rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  mt_apply (wpStop_m_bl (i := 15) (dest := 0x1010328#64) (retAddr := 0x10105f4#64 + 0x40#64)
    (rb := rb5) rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  let rb5_ret : MachineRegs := rb5.writeReg64 .x30 (0x10105f4#64 + 0x40#64)
  mt_apply (rt.chan_init_spec (pc := 0x1010328#64) (ch := 0x1020820#64) (buf := 0x1030878#64)
    (cap := 64) (bs := List.replicate 40 0#8) (F := iprop(emp)) (rb := rb5_ret) (r := none)
    rfl (by reg_proj [rb5_ret, rb5, rb4b, rb4a]) (by reg_proj [rb5_ret, rb5, rb4b])
    (by reg_proj [rb5_ret, rb5]; rfl) List.length_replicate)
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hGJobs]; · mt_exact hGJobs
  mt_splitl []; · mt_frame
  mt_intro hR hEx hJInit _
  rw [show rb5_ret.x30 = 0x10105f4#64 + 0x40#64 by reg_proj [rb5_ret]]
  -- +0x40..+0x54: mt_chan_init(&g_results, g_res_buf, 64)
  mt_apply (wpStop_m_nop_adr (i := 16) (rd := .x0) (target := 0x1020848#64)
    (pc' := 0x10105f4#64 + 0x48#64) (rb := rb5_ret) rfl rfl rfl rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  let rb5a : MachineRegs := rb5_ret.writeReg64 .x0 0x1020848#64
  mt_apply (wpStop_m_nop_adr (i := 18) (rd := .x1) (target := 0x1030e78#64)
    (pc' := 0x10105f4#64 + 0x50#64) (rb := rb5a) rfl rfl rfl rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  let rb5b : MachineRegs := rb5a.writeReg64 .x1 0x1030e78#64
  let rb6 : MachineRegs := rb5b.writeReg64 .x2 64#64
  mt_apply (wpStop_m_pure (i := 20) (pc' := 0x10105f4#64 + 0x54#64) (rb := rb5b) (rb' := rb6)
    rfl rfl (ev_mov_x2_64 rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  mt_apply (wpStop_m_bl (i := 21) (dest := 0x1010328#64) (retAddr := 0x10105f4#64 + 0x58#64)
    (rb := rb6) rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  let rb6_ret : MachineRegs := rb6.writeReg64 .x30 (0x10105f4#64 + 0x58#64)
  mt_apply (rt.chan_init_spec (pc := 0x1010328#64) (ch := 0x1020848#64) (buf := 0x1030e78#64)
    (cap := 64) (bs := List.replicate 40 0#8) (F := iprop(emp)) (rb := rb6_ret) (r := none)
    rfl (by reg_proj [rb6_ret, rb6, rb5b, rb5a]) (by reg_proj [rb6_ret, rb6, rb5b])
    (by reg_proj [rb6_ret, rb6]; rfl) List.length_replicate)
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hGRes]; · mt_exact hGRes
  mt_splitl []; · mt_frame
  mt_intro hR hEx hRInit _
  rw [show rb6_ret.x30 = 0x10105f4#64 + 0x58#64 by reg_proj [rb6_ret]]
  -- +0x58..+0x64: nop; adr x20, g_wg; mov x0, x20; bl mt_wg_init
  mt_apply (wpStop_m_nop_adr (i := 22) (rd := .x20) (target := 0x1020870#64)
    (pc' := 0x10105f4#64 + 0x60#64) (rb := rb6_ret) rfl rfl rfl rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  let rb6a : MachineRegs := rb6_ret.writeReg64 .x20 0x1020870#64
  let rb7 : MachineRegs := rb6a.writeReg64 .x0 0x1020870#64
  mt_apply (wpStop_m_pure (i := 24) (pc' := 0x10105f4#64 + 0x64#64) (rb := rb6a) (rb' := rb7)
    rfl rfl (ev_mov_x0_x20 rfl (by reg_proj [rb6a])))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  mt_apply (wpStop_m_bl (i := 25) (dest := 0x10102c8#64) (retAddr := 0x10105f4#64 + 0x68#64)
    (rb := rb7) rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  mt_apply (entails_cut (A := ptsToBytes (Extra := FanoutExtra) 0x1020870#64 (.own 1) (List.replicate 4 0#8))
    (B := ptsTo32 0x1020870#64 (.own 1) 0#32)
    (by rw [show List.replicate 4 (0#8 : BitVec 8) = leBytes32 0#32 from rfl, ptsToBytes_leBytes32_eq]))
  mt_splitl [hGWg]; · mt_exact hGWg
  mt_intro hGWg32
  let rb7_ret : MachineRegs := rb7.writeReg64 .x30 (0x10105f4#64 + 0x68#64)
  mt_apply (rt.wg_init_spec (pc := 0x10102c8#64) (wg := 0x1020870#64) (old := 0#32)
    (rb := rb7_ret) (r := none) rfl (by reg_proj [rb7_ret, rb7]))
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hGWg32]; · mt_exact hGWg32
  mt_intro hR hEx hGWg32
  rw [show rb7_ret.x30 = 0x10105f4#64 + 0x68#64 by reg_proj [rb7_ret]]
  -- Allocate all ghost state & sealed concurrency invariants via `wpStop_fupd`
  mt_apply (wpStop_fupd (Extra := FanoutExtra) (prog := Program.pureMem) (stop := stop) (tid := mainTid)
    (E := ⊤) (pc := 0x10105f4#64 + 0x68#64))
  mt_apply (entails_cut (fanout_ghost_alloc N_acct ⊤ 0x1020874#64 dataBytes len nchunks))
  mt_splitl []; · mt_frame
  mt_intro hGAlloc; mt_mod hGAlloc as hGRes0
  mt_cases hGRes0 as ⟨%γ, ⟨#hAcct, ⟨hJGh, ⟨hRGh, ⟨hJSent, ⟨hJCl, ⟨hRPo, ⟨hW0, ⟨hW1, ⟨hW2, ⟨hW3, hToks⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut (rt.chan_alloc N_jobs_mu N_jobs_seq ⊤ (ch := 0x1020820#64) (buf := 0x1030878#64)
    (cap := 64) (bufBs := List.replicate 1536 0#8) (jobsGhost γ 0x1020874#64 len nchunks)
    ns_jobs_disj (by decide) (by decide) (by decide) (by decide) List.length_replicate))
  mt_splitl [hJInit, hGJBuf, hJGh]
  · mt_splitl [hJInit]; · mt_exact hJInit
    mt_splitl [hGJBuf]; · mt_exact hGJBuf
    mt_exact hJGh
  mt_intro hCJM; mt_mod hCJM as hCJ0; mt_cases hCJ0 as #hJobsInv
  mt_apply (entails_cut (rt.chan_alloc N_res_mu N_res_seq ⊤ (ch := 0x1020848#64) (buf := 0x1030e78#64)
    (cap := 64) (bufBs := List.replicate 1536 0#8) (resGhost γ dataBytes len nchunks)
    ns_res_disj (by decide) (by decide) (by decide) (by decide) List.length_replicate))
  mt_splitl [hRInit, hGRBuf, hRGh]
  · mt_splitl [hRInit]; · mt_exact hRInit
    mt_splitl [hGRBuf]; · mt_exact hGRBuf
    mt_exact hRGh
  mt_intro hCRM; mt_mod hCRM as hCR0; mt_cases hCR0 as #hResInv
  mt_apply (entails_cut (rt.wg_alloc N_wg ⊤ (wg := 0x1020870#64) 4 (workerPost γ nchunks)
    (by decide) (by decide) (by decide)))
  mt_splitl [hGWg32]; · mt_exact hGWg32
  mt_intro hWgM; mt_mod hWgM as hWg0; mt_cases hWg0 as ⟨%γWg, ⟨#hWgInv, ⟨hWgAdd, hWgWait⟩⟩⟩
  mt_modintro
  -- Pack persistent `MainCtx`
  mt_apply (entails_cut (A := iprop(codeWords (Extra := FanoutExtra) 0x10105f4#64 mainWords ∗
      (workerCode ∗ rt.RuntimeCode ∗
       rt.Chan N_jobs_mu N_jobs_seq 0x1020820#64 0x1030878#64 64 (jobsGhost γ 0x1020874#64 len nchunks) ∗
       rt.Chan N_res_mu N_res_seq 0x1020848#64 0x1030e78#64 64 (resGhost γ dataBytes len nchunks) ∗
       rt.WaitGroup N_wg 0x1020870#64 γWg 4 (workerPost γ nchunks) ∗
       AcctInv N_acct γ nchunks ∗ erasedTrace)))
    (B := MainCtx rt γ γWg dataBytes len nchunks) (by unfold MainCtx; rw [fanoutCtx_eq]))
  mt_splitl []
  · mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hWCode
    mt_splitl []; · mt_exact hRT
    mt_splitl []; · mt_exact hJobsInv
    mt_splitl []; · mt_exact hResInv
    mt_splitl []; · mt_exact hWgInv
    mt_splitl []; · mt_exact hAcct
    mt_exact hEr
  mt_intro #hMCtx
  mt_apply (c_main_spawn_from_68 rt (γ := γ) (γWg := γWg) (rb7 := rb7_ret) (retPc := retPc)
    (v25 := v25) (v24 := v24) (v23 := v23) (v22 := v22) (v21 := v21) (v20 := v20) (v19 := v19)
    (oldRes := oldRes)
    hlen_le hdlen rfl hnchunks_le hnchunks_len hsp1_16
    (by reg_proj [rb7_ret, rb7, rb6a, rb6_ret, rb6, rb5b, rb5a, rb5_ret, rb5, rb4b, rb4a, rb4, hsp3])
    (by reg_proj [rb7_ret, rb7, rb6a, rb6_ret, rb6, rb5b, rb5a, rb5_ret, rb5, rb4b, rb4a, rb4])
    (by reg_proj [rb7_ret, rb7, rb6a]))
  mt_splitl []; · mt_exact hMCtx
  mt_splitl [hSingle]; · mt_exact hSingle
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hTp]; · mt_exact hTp
  mt_splitl [hSas]; · mt_exact hSas
  mt_splitl [hSm]; · mt_exact hSm
  mt_splitl [hStk64]; · mt_exact hStk64
  mt_splitl [hResMsg]; · mt_exact hResMsg
  mt_splitl [hGData]; · mt_exact hGData
  mt_splitl [hGStacks]; · mt_exact hGStacks
  mt_splitl [hGSeen]; · mt_exact hGSeen
  mt_splitl [hGGot]; · mt_exact hGGot
  mt_splitl [hJSent]; · mt_exact hJSent
  mt_splitl [hJCl]; · mt_exact hJCl
  mt_splitl [hRPo]; · mt_exact hRPo
  mt_splitl [hW0]; · mt_exact hW0
  mt_splitl [hW1]; · mt_exact hW1
  mt_splitl [hW2]; · mt_exact hW2
  mt_splitl [hW3]; · mt_exact hW3
  mt_splitl [hToks]; · mt_exact hToks
  mt_splitl [hWgAdd]; · mt_exact hWgAdd
  mt_splitl [hWgWait]; · mt_exact hWgWait
  mt_splitl [hSaved]; · mt_exact hSaved
  mt_exact hRet

/-! ## 5. Full Parametric `c_main_spec` (`0x10105f4`) -/

public theorem c_main_spec
    {stop : MtState → List Arm64.Effect → Prop}
    {stdinBs : List (BitVec 8)} {sp0 retPc : BitVec 64} {rb : MachineRegs}
    (hsp16 : sp0.toNat % 16 = 0) (hsp : rb.sp = sp0) (hx30 : rb.x30 = retPc) :
    iprop(workerCode ∗ mainCode ∗ rt.RuntimeCode ∗
          erasedTrace ∗
          singleThread (.own 1) ∗
          regsOwnAt mainTid rb ∗ exclMonAt mainTid none ∗
          tpidrOwnAt mainTid .discard 0#64 ∗
          ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
          ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
          ownMtFrag (atTid mainTid (fragStdin stdinBs)) ∗
          ptsToBytes (sp0 - 160#64) (.own 1) (List.replicate 160 0#8) ∗
          ptsToBytes 0x1020820#64 (.own 1) (List.replicate 40 0#8) ∗
          ptsToBytes 0x1020848#64 (.own 1) (List.replicate 40 0#8) ∗
          ptsToBytes 0x1020870#64 (.own 1) (List.replicate 4 0#8) ∗
          ptsToBytes 0x1020874#64 (.own 1) (List.replicate 65536 0#8) ∗
          ptsToBytes 0x1030878#64 (.own 1) (List.replicate 1536 0#8) ∗
          ptsToBytes 0x1030e78#64 (.own 1) (List.replicate 1536 0#8) ∗
          ptsToBytes 0x1031480#64 (.own 1) (List.replicate 32768 0#8) ∗
          ptsToBytes 0x1039480#64 (.own 1) (List.replicate 64 0#8) ∗
          ptsToBytes 0x10394c0#64 (.own 1) (List.replicate 256 0#8) ∗
          (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗
            wpStop Program.pureMem stop mainTid ⊤ retPc)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ 0x10105f4#64 := by
  let sp1 : BitVec 64 := sp0 - 0x60#64
  have hsp1_16 : sp1.toNat % 16 = 0 := by
    change (sp0 - 0x60#64).toNat % 16 = 0
    have hsub := BitVec.toNat_sub sp0 0x60#64
    have h60 : (0x60#64 : BitVec 64).toNat = 96 := rfl
    rw [h60] at hsub; omega
  mt_start as ⟨#hWCode, ⟨#hMCodeWrap, ⟨#hRT, ⟨#hEr, ⟨hSingle, ⟨hR, ⟨hEx, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hIn, ⟨hStkAll, ⟨hGJobs, ⟨hGRes, ⟨hGWg, ⟨hGData, ⟨hGJBuf, ⟨hGRBuf, ⟨hGStacks, ⟨hGSeen, ⟨hGGot, hRet⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut mainCode_to_codeWords); mt_splitl []; · mt_exact hMCodeWrap
  mt_intro #hCode
  -- Carve 160B main stack
  mt_apply (entails_cut (c_main_carve_stack sp0 sp1 rfl))
  mt_splitl [hStkAll]; · mt_exact hStkAll
  mt_intro ⟨hStk64, ⟨_, ⟨hResRaw, ⟨hS30, ⟨hS25, ⟨hS24, ⟨hS23, ⟨hS22, ⟨hS21, ⟨hS20, hS19⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut (ptsToMsg_of_ptsToBytes24 (sp1 + 8#64) (List.replicate 24 0#8) List.length_replicate))
  mt_splitl [hResRaw]; · mt_exact hResRaw
  mt_intro ⟨%oldRes, hResMsg⟩
  -- +0x00: sub sp, sp, #0x60
  let rb1 : MachineRegs := rb.writeReg64 .sp sp1
  mt_apply (wpStop_m_pure (i := 0) (pc' := 0x10105f4#64 + 4#64) (rb := rb) (rb' := rb1)
    rfl rfl (evalPure_subImm64 .sp 0x60#12 (by decide) rfl (by reg_proj [hsp]) rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x04..+0x08: nop; adr x0, g_data
  mt_apply (wpStop_m_nop_adr (i := 1) (rd := .x0) (target := 0x1020874#64)
    (pc' := 0x10105f4#64 + 0xc#64) (rb := rb1) rfl rfl rfl rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x0c: mov w1, #0x10000
  let rb1' : MachineRegs := rb1.writeReg64 .x0 0x1020874#64
  let rb2 : MachineRegs := rb1'.writeReg64 .x1 0x10000#64
  mt_apply (wpStop_m_pure (i := 3) (pc' := 0x10105f4#64 + 0x10#64) (rb := rb1') (rb' := rb2)
    rfl rfl (evalPure_movz32 1#16 16 (by decide) rfl rfl))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x10..+0x1c: save x30, x25..x19
  have hsp2 : rb2.sp = sp1 := by reg_proj [rb2, rb1', rb1]
  mt_apply (wpStop_m_stp64_sp (i := 4) (pc' := 0x10105f4#64 + 0x14#64)
    (sp1 := sp1) (off := 0x20#64) (off2 := 0x28#64) (rt1 := .x30) (rt2 := .x25)
    (old1 := 0#64) (old2 := 0#64) (val1 := retPc) (val2 := rb.x25) (r := none)
    rfl rfl rfl (by decide) hsp1_16 hsp2 (add_off_eq sp1 _ _ _ rfl)
    (by reg_proj [rb2, rb1', rb1, hx30]) (by reg_proj [rb2, rb1', rb1]))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hS30]; · mt_exact hS30
  mt_splitl [hS25]; · mt_exact hS25
  mt_intro ⟨hR, ⟨hEx, ⟨hS30, hS25⟩⟩⟩
  mt_apply (wpStop_m_stp64_sp (i := 5) (pc' := 0x10105f4#64 + 0x18#64)
    (sp1 := sp1) (off := 0x30#64) (off2 := 0x38#64) (rt1 := .x24) (rt2 := .x23)
    (old1 := 0#64) (old2 := 0#64) (val1 := rb.x24) (val2 := rb.x23) (r := none)
    rfl rfl rfl (by decide) hsp1_16 hsp2 (add_off_eq sp1 _ _ _ rfl)
    (by reg_proj [rb2, rb1', rb1]) (by reg_proj [rb2, rb1', rb1]))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hS24]; · mt_exact hS24
  mt_splitl [hS23]; · mt_exact hS23
  mt_intro ⟨hR, ⟨hEx, ⟨hS24, hS23⟩⟩⟩
  mt_apply (wpStop_m_stp64_sp (i := 6) (pc' := 0x10105f4#64 + 0x1c#64)
    (sp1 := sp1) (off := 0x40#64) (off2 := 0x48#64) (rt1 := .x22) (rt2 := .x21)
    (old1 := 0#64) (old2 := 0#64) (val1 := rb.x22) (val2 := rb.x21) (r := none)
    rfl rfl rfl (by decide) hsp1_16 hsp2 (add_off_eq sp1 _ _ _ rfl)
    (by reg_proj [rb2, rb1', rb1]) (by reg_proj [rb2, rb1', rb1]))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hS22]; · mt_exact hS22
  mt_splitl [hS21]; · mt_exact hS21
  mt_intro ⟨hR, ⟨hEx, ⟨hS22, hS21⟩⟩⟩
  mt_apply (wpStop_m_stp64_sp (i := 7) (pc' := 0x10105f4#64 + 0x20#64)
    (sp1 := sp1) (off := 0x50#64) (off2 := 0x58#64) (rt1 := .x20) (rt2 := .x19)
    (old1 := 0#64) (old2 := 0#64) (val1 := rb.x20) (val2 := rb.x19) (r := none)
    rfl rfl rfl (by decide) hsp1_16 hsp2 (add_off_eq sp1 _ _ _ rfl)
    (by reg_proj [rb2, rb1', rb1]) (by reg_proj [rb2, rb1', rb1]))
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hS20]; · mt_exact hS20
  mt_splitl [hS19]; · mt_exact hS19
  mt_intro ⟨hR, ⟨hEx, ⟨hS20, hS19⟩⟩⟩
  -- Pack 8 saved slots into opaque `SavedRegs`
  mt_apply (entails_cut (A := iprop(ptsTo64 (Extra := FanoutExtra) (sp1 + 0x20#64) (.own 1) retPc ∗
      ptsTo64 (sp1 + 0x28#64) (.own 1) rb.x25 ∗ ptsTo64 (sp1 + 0x30#64) (.own 1) rb.x24 ∗
      ptsTo64 (sp1 + 0x38#64) (.own 1) rb.x23 ∗ ptsTo64 (sp1 + 0x40#64) (.own 1) rb.x22 ∗
      ptsTo64 (sp1 + 0x48#64) (.own 1) rb.x21 ∗ ptsTo64 (sp1 + 0x50#64) (.own 1) rb.x20 ∗
      ptsTo64 (sp1 + 0x58#64) (.own 1) rb.x19))
    (B := SavedRegs sp1 retPc rb.x25 rb.x24 rb.x23 rb.x22 rb.x21 rb.x20 rb.x19)
    (by unfold SavedRegs; exact .rfl))
  mt_splitl [hS30, hS25, hS24, hS23, hS22, hS21, hS20, hS19]
  · mt_splitl [hS30]; · mt_exact hS30
    mt_splitl [hS25]; · mt_exact hS25
    mt_splitl [hS24]; · mt_exact hS24
    mt_splitl [hS23]; · mt_exact hS23
    mt_splitl [hS22]; · mt_exact hS22
    mt_splitl [hS21]; · mt_exact hS21
    mt_splitl [hS20]; · mt_exact hS20
    mt_exact hS19
  mt_intro hSaved
  -- +0x20: bl mt_read_stdin_limit
  mt_apply (wpStop_m_bl (i := 8) (dest := 0x101021c#64) (retAddr := 0x10105f4#64 + 0x24#64)
    (rb := rb2) rfl rfl (by decide) rfl rfl)
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- Call mt_read_stdin_limit(g_data, 65536)
  let rb2ret : MachineRegs := rb2.writeReg64 .x30 (0x10105f4#64 + 0x24#64)
  have hStdin := rt.read_stdin_limit_spec (stop := stop) (tid := mainTid) (E := ⊤)
    (buf := 0x1020874#64) (rem := stdinBs) (oldBuf := List.replicate 65536 0#8) (limit := 65536)
    (rb := rb2ret) (r := none)
    (by reg_proj [rb2ret, rb2, rb1']) (by reg_proj [rb2ret, rb2])
    (by rw [List.length_replicate]) (by decide) (by rw [List.length_replicate]; decide)
  dsimp only at hStdin
  mt_apply hStdin
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hIn]; · mt_exact hIn
  mt_splitl [hGData]; · mt_exact hGData
  mt_splitl [hEx]; · mt_exact hEx
  mt_intro %rb3 %hpost3 hR _ hGData hEx
  rw [show rb2ret.x30 = 0x10105f4#64 + 0x24#64 by reg_proj [rb2ret]]
  obtain ⟨hpcr3, hx0_3⟩ := hpost3
  have hsp3 : rb3.sp = sp1 := by rw [hpcr3.2.2.2.2.2.2.2.2.2.2.2.2]; reg_proj [rb2ret, hsp2]
  let gotIn : List (BitVec 8) := stdinBs.take 65536
  let len : Nat := gotIn.length
  let dataBytes : List (BitVec 8) := gotIn ++ (List.replicate 65536 0#8).drop len
  have hlen_le : len ≤ 65536 := by simp only [len, gotIn, List.length_take]; exact Nat.min_le_left _ _
  have hdlen : dataBytes.length = 65536 := by
    simp only [dataBytes, List.length_append, List.length_drop, List.length_replicate]; omega
  mt_apply (c_main_init_from_24 rt (dataBytes := dataBytes) (len := len)
    (retPc := retPc) (v25 := rb.x25) (v24 := rb.x24) (v23 := rb.x23) (v22 := rb.x22)
    (v21 := rb.x21) (v20 := rb.x20) (v19 := rb.x19) (oldRes := oldRes)
    hlen_le hdlen hsp1_16 hsp3 hx0_3)
  mt_splitl []; · mt_exact hWCode
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hEr
  mt_splitl [hSingle]; · mt_exact hSingle
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hTp]; · mt_exact hTp
  mt_splitl [hSas]; · mt_exact hSas
  mt_splitl [hSm]; · mt_exact hSm
  mt_splitl [hStk64]; · mt_exact hStk64
  mt_splitl [hResMsg]; · mt_exact hResMsg
  mt_splitl [hGJobs]; · mt_exact hGJobs
  mt_splitl [hGRes]; · mt_exact hGRes
  mt_splitl [hGWg]; · mt_exact hGWg
  mt_splitl [hGData]; · mt_exact hGData
  mt_splitl [hGJBuf]; · mt_exact hGJBuf
  mt_splitl [hGRBuf]; · mt_exact hGRBuf
  mt_splitl [hGStacks]; · mt_exact hGStacks
  mt_splitl [hGSeen]; · mt_exact hGSeen
  mt_splitl [hGGot]; · mt_exact hGGot
  mt_splitl [hSaved]; · mt_exact hSaved
  mt_exact hRet

end ParametricMain

end CaseStudies.MiniThreadRT.Proofs.Programs.FanoutCrc32
