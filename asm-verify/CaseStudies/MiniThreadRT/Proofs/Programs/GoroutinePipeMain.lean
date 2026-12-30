/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
public import CaseStudies.MiniThreadRT.Proofs.Programs.GoroutinePipeHelpers
public import CaseStudies.MiniThreadRT.Proofs.Programs.GoroutinePipeProducer
import ProofLib.Arm64.Object.ElfSlice

/-!
# Parametric Consumer / Entry Proof (`c_main`) for `goroutine_pipe`

Proves `c_main_spec` parametrically over an abstract sealed runtime
`rt : MiniThreadRTIface Extra goroutinePipeAddrs` and abstract `LinkPlacement`, without
importing `Runtime/Impl.lean`, `Generated/*`, or `ProofLib.Process.FastElf`.
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.GoroutinePipe

open Arm64 Arm64.Process
open AtomSep.MtIris AtomSep.ObjLink
open AtomSep (MachineRegs fragCodeAt fragStdin fragStdout fragStderr fragFsEntries fragSigAltStack fragSigMask)
open ProofLib.Arm64.Concurrent.Lib ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT.Proofs.Runtime
open Iris Iris.BI

/-! ## 1. `c_main` Machine-Word Template & Relocation Bundle -/

@[expose] public def cMainWords : List (BitVec 32) :=
  [ 0xd10143ff#32, 0xa9044ff4#32, 0x90000014#32, 0x91000294#32
  , 0xaa1403e0#32, 0x52a00021#32, 0xa9025ffe#32, 0xa90357f6#32
  , 0x94000000#32, 0x90000015#32, 0x910002b5#32, 0xaa0003f3#32
  , 0x90000001#32, 0x91000021#32, 0xaa1503e0#32, 0x52800082#32
  , 0x94000000#32, 0x90000001#32, 0x91000021#32, 0x90000000#32
  , 0x91000000#32, 0x90000002#32, 0x91000042#32, 0xa9004c34#32
  , 0x94000000#32, 0x910023e1#32, 0xaa1503e0#32, 0x94000000#32
  , 0xaa1f03f5#32, 0x340002e0#32, 0x90000014#32, 0x91000294#32
  , 0x52a00036#32, 0x90000017#32, 0x910002f7#32, 0xf9400be8#32
  , 0xcb1502c9#32, 0xeb09011f#32, 0x54000388#32, 0xb4000108#32
  , 0xf94007e9#32, 0x8b1502ea#32, 0xaa0803eb#32, 0x3840152c#32
  , 0xf100056b#32, 0x3800154c#32, 0x54ffffa1#32, 0x910023e1#32
  , 0xaa1403e0#32, 0x8b150115#32, 0x94000000#32, 0x35fffe00#32
  , 0xeb1302bf#32, 0x54000201#32, 0x90000000#32, 0x91000000#32
  , 0x90000001#32, 0x91000021#32, 0xaa1303e2#32, 0x94000000#32
  , 0x34000120#32, 0xa9444ff4#32, 0xa94357f6#32, 0xa9425ffe#32
  , 0x910143ff#32, 0xd65f03c0#32, 0x90000000#32, 0x91000000#32
  , 0x94000000#32, 0x90000000#32, 0x91000000#32, 0x94000000#32 ]

public structure MainDataIds where
  gChId : AtomId
  gDataId : AtomId
  gChBufId : AtomId
  gCtxId : AtomId
  gStackId : AtomId
  gOutId : AtomId
  str0Id : AtomId
  str19Id : AtomId

@[expose] public def cMainRelocs (ids : MainDataIds) : List RelocSite :=
  [ { offset := 0x08, kind := .adrpHi21, target := .atom ids.gDataId 0, addend := 0 }
  , { offset := 0x0c, kind := .addLo12,  target := .atom ids.gDataId 0, addend := 0 }
  , { offset := 0x20, kind := .call26,   target := .sym "mt_read_stdin_limit" false, addend := 0 }
  , { offset := 0x24, kind := .adrpHi21, target := .atom ids.gChId 0, addend := 0 }
  , { offset := 0x28, kind := .addLo12,  target := .atom ids.gChId 0, addend := 0 }
  , { offset := 0x30, kind := .adrpHi21, target := .atom ids.gChBufId 0, addend := 0 }
  , { offset := 0x34, kind := .addLo12,  target := .atom ids.gChBufId 0, addend := 0 }
  , { offset := 0x40, kind := .call26,   target := .sym "mt_chan_init" false, addend := 0 }
  , { offset := 0x44, kind := .adrpHi21, target := .atom ids.gCtxId 0, addend := 0 }
  , { offset := 0x48, kind := .addLo12,  target := .atom ids.gCtxId 0, addend := 0 }
  , { offset := 0x4c, kind := .adrpHi21, target := .sym "producer_fn" false, addend := 0 }
  , { offset := 0x50, kind := .addLo12,  target := .sym "producer_fn" false, addend := 0 }
  , { offset := 0x54, kind := .adrpHi21, target := .atom ids.gStackId 0, addend := 8192 }
  , { offset := 0x58, kind := .addLo12,  target := .atom ids.gStackId 0, addend := 8192 }
  , { offset := 0x60, kind := .call26,   target := .sym "mt_spawn" false, addend := 0 }
  , { offset := 0x6c, kind := .call26,   target := .sym "mt_chan_recv" false, addend := 0 }
  , { offset := 0x78, kind := .adrpHi21, target := .atom ids.gChId 0, addend := 0 }
  , { offset := 0x7c, kind := .addLo12,  target := .atom ids.gChId 0, addend := 0 }
  , { offset := 0x84, kind := .adrpHi21, target := .atom ids.gOutId 0, addend := 0 }
  , { offset := 0x88, kind := .addLo12,  target := .atom ids.gOutId 0, addend := 0 }
  , { offset := 0xc8, kind := .call26,   target := .sym "mt_chan_recv" false, addend := 0 }
  , { offset := 0xd8, kind := .adrpHi21, target := .atom ids.gOutId 0, addend := 0 }
  , { offset := 0xdc, kind := .addLo12,  target := .atom ids.gOutId 0, addend := 0 }
  , { offset := 0xe0, kind := .adrpHi21, target := .atom ids.gDataId 0, addend := 0 }
  , { offset := 0xe4, kind := .addLo12,  target := .atom ids.gDataId 0, addend := 0 }
  , { offset := 0xec, kind := .call26,   target := .sym "mt_memeq" false, addend := 0 }
  , { offset := 0x108, kind := .adrpHi21, target := .atom ids.str0Id 0, addend := 0 }
  , { offset := 0x10c, kind := .addLo12,  target := .atom ids.str0Id 0, addend := 0 }
  , { offset := 0x110, kind := .call26,   target := .sym "mt_panic" false, addend := 0 }
  , { offset := 0x114, kind := .adrpHi21, target := .atom ids.str19Id 0, addend := 0 }
  , { offset := 0x118, kind := .addLo12,  target := .atom ids.str19Id 0, addend := 0 }
  , { offset := 0x11c, kind := .call26,   target := .sym "mt_panic" false, addend := 0 } ]

/-- Realization & placement side-conditions for `c_main`. -/
public structure CMainAtomSpec (atom : CodeAtom) (ids : MainDataIds)
    (pl : LinkPlacement) (slice : List (BitVec 8)) : Prop where
  real : codeAtomRealizesSlice atom pl slice = true
  bytes : atom.bytes = wordsToBytes cMainWords
  relocs : atom.relocs = cMainRelocs ids
  addr : pl.atomAddr atom.id = cMainPc
  gData : pl.resolveTarget (.atom ids.gDataId 0) 0 = gDataAddr
  gCh : pl.resolveTarget (.atom ids.gChId 0) 0 = gChAddr
  gChBuf : pl.resolveTarget (.atom ids.gChBufId 0) 0 = gChBufAddr
  gCtx : pl.resolveTarget (.atom ids.gCtxId 0) 0 = gCtxAddr
  prodTarget : pl.resolveTarget (.sym "producer_fn" false) 0 = prodPc
  gStackTopRes : pl.resolveTarget (.atom ids.gStackId 0) 8192 = gStackTop
  gOut : pl.resolveTarget (.atom ids.gOutId 0) 0 = gOutAddr
  readSym : pl.symAddr "mt_read_stdin_limit" = readStdinPc
  chanInitSym : pl.symAddr "mt_chan_init" = chanInitPc
  spawnSym : pl.symAddr "mt_spawn" = spawnPc
  chanRecvSym : pl.symAddr "mt_chan_recv" = chanRecvPc
  memeqSym : pl.symAddr "mt_memeq" = memeqPc
  readDef : pl.isUndefWeakTarget (.sym "mt_read_stdin_limit" false) = false
  chanInitDef : pl.isUndefWeakTarget (.sym "mt_chan_init" false) = false
  spawnDef : pl.isUndefWeakTarget (.sym "mt_spawn" false) = false
  chanRecvDef : pl.isUndefWeakTarget (.sym "mt_chan_recv" false) = false
  memeqDef : pl.isUndefWeakTarget (.sym "mt_memeq" false) = false
  readVen : pl.veneerAt atom.id 0x20 = none
  chanInitVen : pl.veneerAt atom.id 0x40 = none
  spawnVen : pl.veneerAt atom.id 0x60 = none
  chanRecv1Ven : pl.veneerAt atom.id 0x6c = none
  chanRecv2Ven : pl.veneerAt atom.id 0xc8 = none
  memeqVen : pl.veneerAt atom.id 0xec = none

private theorem cmain_reloc_none {atom : CodeAtom} {ids : MainDataIds}
    (hrel : atom.relocs = cMainRelocs ids) {off : Nat}
    (hnot : (cMainRelocs ids).all (fun r => r.offset != off) = true) :
    relocSiteAt atom.relocs off = none := by
  rw [hrel]
  unfold relocSiteAt
  exact List.find?_eq_none.mpr fun r hm => by
    have hall := List.all_eq_true.mp hnot r hm
    simpa [bne_iff_ne] using hall

private theorem cmain_adrp {atom : CodeAtom} {ids : MainDataIds}
    (hbytes : atom.bytes = wordsToBytes cMainWords)
    (hrel : atom.relocs = cMainRelocs ids)
    {off : Nat} {rdBits w0 w1 : BitVec 32} {tgt : TargetRef} {addend : Int}
    (hr1 : relocSiteAt (cMainRelocs ids) off = some { offset := off, kind := .adrpHi21, target := tgt, addend := addend })
    (hr2 : relocSiteAt (cMainRelocs ids) (off + 4) = some { offset := off + 4, kind := .addLo12, target := tgt, addend := addend })
    (hw0 : Arm64.word32OfBytesLE (wordsToBytes cMainWords) off = w0)
    (hw1 : Arm64.word32OfBytesLE (wordsToBytes cMainWords) (off + 4) = w1)
    (hrd : w0 &&& 0x1f#32 = rdBits)
    (hcond : (isAdrpWord w0 && isAdrpWord (0x90000000#32 ||| rdBits) &&
      isAddImm64Word w1 && (rdBits == (w1 &&& 0x1f#32)) &&
      (rdBits == ((w1 >>> 5) &&& 0x1f#32)) && (rdBits != 0x1f#32)) = true) :
    relaxableAdrpAddAt atom off =
      some (rdBits, { offset := off, kind := .adrpHi21, target := tgt, addend := addend }) := by
  unfold relaxableAdrpAddAt
  rw [hrel, hr1, hr2, hbytes, hw0, hw1]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    Bool.true_and, hrd]
  simp only [Bool.and_assoc] at hcond ⊢
  rw [hcond]
  rfl

private theorem cmain_call_np {atom : CodeAtom} {ids : MainDataIds} {s : String}
    (hrel : atom.relocs = cMainRelocs ids) {off : Nat}
    (h0 : relocSiteAt (cMainRelocs ids) off = some { offset := off, kind := .call26, target := .sym s false, addend := 0 })
    (hprev : relocSiteAt (cMainRelocs ids) (off - 4) = none) :
    isInRelaxablePair atom off = false := by
  unfold isInRelaxablePair isRelaxableSecondWord relaxableAdrpAddAt
    relaxableGotPairAt relaxableTlsIePairAt
  rw [hrel, h0, hprev]
  simp

local macro "main_pure" hCode:ident hR:ident hspec:ident halign:ident off:term:max w:term:max hev:term:max : tactic => do
  let extraId := Lean.mkIdent `Extra
  let stopId := Lean.mkIdent `stop
  let tidId := Lean.mkIdent `tid
  let hErId := Lean.mkIdent `hEr
  let hRPat ← `(mtPat| $hR:ident)
  `(tactic| (
    have hst_ := wpStop_atom_pure (Extra := $extraId) (prog := Program.pureMem) (stop := $stopId) (tid := $tidId) (E := ⊤)
      (off := $off) (w := $w) ($hspec).real $halign
      (by decide) (by rw [($hspec).bytes]; decide +kernel)
      (cmain_reloc_none ($hspec).relocs (by simp [cMainRelocs]))
      (by rw [($hspec).bytes]; decide +kernel)
      (by rw [($hspec).addr]; exact $hev)
    rw [($hspec).addr] at hst_
    mt_apply hst_; mt_splitl []; · mt_exact $hCode
    mt_splitl []; · mt_exact $hErId
    mt_splitl [$hR]; · mt_exact $hR
    mt_intro $hRPat))

local macro "main_adrp" hCode:ident hR:ident hspec:ident halign:ident off:term:max rdBits:term:max tgt:term:max addend:term:max hres:term:max rd:term:max rb:term:max : tactic => do
  let extraId := Lean.mkIdent `Extra
  let stopId := Lean.mkIdent `stop
  let tidId := Lean.mkIdent `tid
  let hErId := Lean.mkIdent `hEr
  let hRPat ← `(mtPat| $hR:ident)
  `(tactic| (
    have hadrp_ := wpStop_atom_adrpAdd (Extra := $extraId) (prog := Program.pureMem) (stop := $stopId) (tid := $tidId) (E := ⊤)
      (off := $off) (rdBits := $rdBits)
      (r1 := { offset := $off, kind := .adrpHi21, target := $tgt, addend := $addend })
      (rd := $rd) (rb := $rb) ($hspec).real $halign
      (cmain_adrp ($hspec).bytes ($hspec).relocs
        (by simp [cMainRelocs, relocSiteAt]) (by simp [cMainRelocs, relocSiteAt])
        rfl rfl (by decide +kernel) (by decide +kernel))
      (by rw [($hspec).bytes]; decide +kernel) (by rw [($hspec).bytes]; decide +kernel)
      (by rw [($hspec).bytes]; decide +kernel) (by rw [($hspec).bytes]; decide +kernel)
      (by rw [($hspec).bytes]; decide +kernel) (by decide +kernel)
      (by decide) (by decide)
    dsimp only at hadrp_
    rw [($hspec).addr, $hres:term] at hadrp_
    mt_apply hadrp_; mt_splitl []; · mt_exact $hCode
    mt_splitl []; · mt_exact $hErId
    mt_splitl [$hR]; · mt_exact $hR
    mt_intro $hRPat))

local macro "main_call" hCode:ident hR:ident hspec:ident halign:ident off:term:max sym:term:max hsym:term:max hdef:term:max hven:term:max rb:term:max : tactic => do
  let extraId := Lean.mkIdent `Extra
  let idsId := Lean.mkIdent `ids
  let stopId := Lean.mkIdent `stop
  let tidId := Lean.mkIdent `tid
  let hErId := Lean.mkIdent `hEr
  let hRPat ← `(mtPat| $hR:ident)
  `(tactic| (
    have hrel_ : relocSiteAt (cMainRelocs $idsId) $off = some { offset := $off, kind := .call26, target := .sym $sym false, addend := 0 } := by
      simp [cMainRelocs, relocSiteAt]
    have hcall_ := wpStop_atom_call26 (Extra := $extraId) (prog := Program.pureMem) (stop := $stopId) (tid := $tidId) (E := ⊤)
      (off := $off) (sym := $sym) (rb := $rb)
      ($hspec).real $halign (by rw [($hspec).relocs]; exact hrel_)
      (cmain_call_np ($hspec).relocs hrel_ (by simp [cMainRelocs, relocSiteAt]))
      (by rw [($hspec).bytes]; decide +kernel) $hdef $hven
    dsimp only at hcall_
    rw [($hspec).addr, $hsym:term] at hcall_
    mt_apply hcall_; mt_splitl []; · mt_exact $hCode
    mt_splitl []; · mt_exact $hErId
    mt_splitl [$hR]; · mt_exact $hR
    mt_intro $hRPat))

/-! ## 2. Parametric Proofs for `c_main` (`+0x00..+0x104`) -/

section ParametricMain
variable {Extra : Nat → Iris.GFunctor}
variable [InConstG Extra (GhostVarUR (Nat × Bool))] [InConstG Extra (GhostVarUR Nat)]
variable (rt : MiniThreadRTIface Extra goroutinePipeAddrs)

omit [InConstG Extra (GhostVarUR (Nat × Bool))] [InConstG Extra (GhostVarUR Nat)] in
private theorem c_main_epilogue
    {stop : MtState → List Arm64.Effect → Prop}
    {sp0 retAddr s20 s19 s22 s21 s23 : BitVec 64}
    {data outTail : List (BitVec 8)} {rb : MachineRegs}
    {mainAtom : CodeAtom} {ids : MainDataIds} {pl : LinkPlacement} {mainSlice : List (BitVec 8)}
    (hspec : CMainAtomSpec mainAtom ids pl mainSlice)
    (hsp0_16 : sp0.toNat % 16 = 0)
    (hlen_le : data.length ≤ 65536) (hout_len : outTail.length = 65536 - data.length)
    (hsp : rb.sp = sp0 - 0x50#64)
    (hx19 : rb.x19 = BitVec.ofNat 64 data.length)
    (hx21 : rb.x21 = BitVec.ofNat 64 data.length) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt cMainPc mainSlice)) ∗
          rt.RuntimeCode ∗
          erasedTrace ∗ regsOwnAt mainTid rb ∗
          ptsToBytes gDataAddr (.own 1) data ∗
          ptsToBytes gOutAddr (.own 1) (data ++ outTail) ∗
          ptsTo64 (sp0 - 0x50#64 + 0x20#64) (.own 1) retAddr ∗ ptsTo64 (sp0 - 0x50#64 + 0x28#64) (.own 1) s23 ∗
          ptsTo64 (sp0 - 0x50#64 + 0x30#64) (.own 1) s22 ∗ ptsTo64 (sp0 - 0x50#64 + 0x38#64) (.own 1) s21 ∗
          ptsTo64 (sp0 - 0x50#64 + 0x40#64) (.own 1) s20 ∗ ptsTo64 (sp0 - 0x50#64 + 0x48#64) (.own 1) s19 ∗
          (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗ wpStop Program.pureMem stop mainTid ⊤ retAddr)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ (cMainPc + 0xd0#64) := by
  let tid := mainTid
  let sp1 := sp0 - 0x50#64
  have hsp1_16 : sp1.toNat % 16 = 0 := mod16_sub hsp0_16 (by decide)
  have hmain_align : (pl.atomAddr mainAtom.id).toNat % 4 = 0 := by rw [hspec.addr]; decide
  mt_start as ⟨#hMain, ⟨#hRt, ⟨#hEr, ⟨hR, ⟨hData, ⟨hOut,
    ⟨hS20, ⟨hS28, ⟨hS30, ⟨hS38, ⟨hS40, ⟨hS48, hRet⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- +0xd0: cmp x21, x19
  let ps := AtomSep.subPState (BitVec.ofNat 64 data.length) (BitVec.ofNat 64 data.length)
  let rb1 : MachineRegs := { rb with pstate := ps }
  have hevd0 : evalPureWord? (cMainPc + 0xd0#64) 0xeb1302bf#32 rb = some (cMainPc + 0xd4#64, rb1) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0xeb1302bf#32 = some (.addSubShift .W64 .SUBS .xzr .x21 .x19 .LSL 0) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.setPState, hx21, hx19, ps, rb1,
      show cMainPc + 0xd0#64 + 4#64 = cMainPc + 0xd4#64 by bv_omega]
  main_pure hMain hR hspec hmain_align 0xd0 0xeb1302bf#32 hevd0
  -- +0xd4: b.ne +0x114 (not taken)
  have hne_false : ConditionHolds .NE rb1.pstate = false := by
    change ConditionHolds .NE ps = false; dsimp only [ps]; rw [AtomSep.conditionHolds_NE_subPState]; simp
  have hevd4 : evalPureWord? (cMainPc + 0xd4#64) 0x54000201#32 rb1 = some (cMainPc + 0xd8#64, rb1) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x54000201#32 = some (.bCond .NE 0x40#64) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, hne_false,
      show cMainPc + 0xd4#64 + 4#64 = cMainPc + 0xd8#64 by bv_omega]
  main_pure hMain hR hspec hmain_align 0xd4 0x54000201#32 hevd4
  -- +0xd8..+0xe4: adrp/add x0, g_out; adrp/add x1, g_data
  main_adrp hMain hR hspec hmain_align 0xd8 0#32 (.atom ids.gOutId 0) 0 hspec.gOut .x0 rb1
  let rb2 := rb1.writeReg64 .x0 gOutAddr
  main_adrp hMain hR hspec hmain_align 0xe0 1#32 (.atom ids.gDataId 0) 0 hspec.gData .x1 rb2
  let rb3 := rb2.writeReg64 .x1 gDataAddr
  -- +0xe8: mov x2, x19
  let rb4 : MachineRegs := { rb3 with x2 := BitVec.ofNat 64 data.length }
  have heve8 : evalPureWord? (cMainPc + 0xe8#64) 0xaa1303e2#32 rb3 = some (cMainPc + 0xec#64, rb4) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0xaa1303e2#32 = some (.logicalShift .W64 .ORR .x2 .xzr .x19 .LSL 0) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb3, rb2, rb1, rb4, hx19,
      show cMainPc + 0xe8#64 + 4#64 = cMainPc + 0xec#64 by bv_omega]
  main_pure hMain hR hspec hmain_align 0xe8 0xaa1303e2#32 heve8
  -- +0xec: bl mt_memeq
  main_call hMain hR hspec hmain_align 0xec "mt_memeq" hspec.memeqSym hspec.memeqDef hspec.memeqVen rb4
  let rbCall : MachineRegs := { rb4 with x30 := cMainPc + 0xf0#64 }
  rw [ptsToBytes_append gOutAddr (.own 1) data outTail (by omega)]
  mt_cases hOut as ⟨hOutData, _⟩
  mt_apply (rt.memeq_spec (stop := stop) (tid := mainTid) (E := ⊤)
    (pc := memeqPc) (a := gOutAddr) (b := gDataAddr)
    (rb := rbCall) (dq1 := .own 1) (dq2 := .own 1) (bs1 := data) (bs2 := data) (n := data.length)
    rfl
    (by simp [rbCall, rb4, rb3, rb2, MachineRegs.writeReg64, MachineRegs.writeGpr])
    (by simp [rbCall, rb4, rb3, MachineRegs.writeReg64, MachineRegs.writeGpr])
    (by simp [rbCall, rb4]) rfl rfl (by omega))
  mt_splitl []; · mt_exact hRt
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hOutData]; · mt_exact hOutData
  mt_splitl [hData]; · mt_exact hData
  mt_intro %rb5 %hp5 hR _ _
  rw [show rbCall.x30 = cMainPc + 0xf0#64 from rfl]
  have h5_sp : rb5.sp = sp1 := by
    rw [hp5.1.sp_eq]; simpa [rbCall, rb4, rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr] using hsp
  have h5_x0 : rb5.x0 = 1#64 := by simpa using hp5.2
  -- +0xf0: cbz w0, +0x114 (not taken)
  have hevf0 : evalPureWord? (cMainPc + 0xf0#64) 0x34000120#32 rb5 = some (cMainPc + 0xf4#64, rb5) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x34000120#32 = some (.cbz .W32 false .x0 0x24#64) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg32,
      MachineRegs.readReg64, MachineRegs.readGpr, h5_x0,
      show cMainPc + 0xf0#64 + 4#64 = cMainPc + 0xf4#64 by bv_omega]
  main_pure hMain hR hspec hmain_align 0xf0 0x34000120#32 hevf0
  -- +0xf4, +0xf8, +0xfc: restore callee-saved registers
  have hcwf4 := codeWord_of_atom_noReloc (Extra := Extra) hspec.real (off := 0xf4) (w := 0xa9444ff4#32)
    (by decide) (by rw [hspec.bytes]; decide +kernel)
    (cmain_reloc_none hspec.relocs (by simp [cMainRelocs])) (by rw [hspec.bytes]; decide +kernel)
  rw [hspec.addr] at hcwf4
  mt_apply (wpStop_ldp64_offset (pc := cMainPc + 0xf4#64) (ea := sp1 + 0x40#64) (off := 0x40#64)
    (word := 0xa9444ff4#32) (v1 := s20) (v2 := s19) (dq := .own 1) (rn := .sp) (rt1 := .x20) (rt2 := .x19) (rb := rb5)
    (by decide) (by decide) (fun _ => by rw [h5_sp]; exact hsp1_16) (by simp [MachineRegs.readReg64, h5_sp]))
  mt_splitl []; · mt_apply hcwf4; mt_exact hMain
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hS40]; · mt_exact hS40
  mt_splitl [hS48]; · rw [show sp1 + 0x40#64 + 8#64 = sp1 + 0x48#64 by bv_omega]; mt_exact hS48
  mt_intro hR _ _
  rw [show cMainPc + 0xf4#64 + 4#64 = cMainPc + 0xf8#64 by bv_omega]
  let rb6 := (rb5.writeReg64 .x20 s20).writeReg64 .x19 s19
  have hcwf8 := codeWord_of_atom_noReloc (Extra := Extra) hspec.real (off := 0xf8) (w := 0xa94357f6#32)
    (by decide) (by rw [hspec.bytes]; decide +kernel)
    (cmain_reloc_none hspec.relocs (by simp [cMainRelocs])) (by rw [hspec.bytes]; decide +kernel)
  rw [hspec.addr] at hcwf8
  mt_apply (wpStop_ldp64_offset (pc := cMainPc + 0xf8#64) (ea := sp1 + 0x30#64) (off := 0x30#64)
    (word := 0xa94357f6#32) (v1 := s22) (v2 := s21) (dq := .own 1) (rn := .sp) (rt1 := .x22) (rt2 := .x21) (rb := rb6)
    (by decide) (by decide) (fun _ => by simpa [rb6, MachineRegs.writeReg64, MachineRegs.writeGpr, h5_sp] using hsp1_16)
    (by simp [rb6, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.writeGpr, h5_sp]))
  mt_splitl []; · mt_apply hcwf8; mt_exact hMain
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hS30]; · mt_exact hS30
  mt_splitl [hS38]; · rw [show sp1 + 0x30#64 + 8#64 = sp1 + 0x38#64 by bv_omega]; mt_exact hS38
  mt_intro hR _ _
  rw [show cMainPc + 0xf8#64 + 4#64 = cMainPc + 0xfc#64 by bv_omega]
  let rb7 := (rb6.writeReg64 .x22 s22).writeReg64 .x21 s21
  have hcwfc := codeWord_of_atom_noReloc (Extra := Extra) hspec.real (off := 0xfc) (w := 0xa9425ffe#32)
    (by decide) (by rw [hspec.bytes]; decide +kernel)
    (cmain_reloc_none hspec.relocs (by simp [cMainRelocs])) (by rw [hspec.bytes]; decide +kernel)
  rw [hspec.addr] at hcwfc
  mt_apply (wpStop_ldp64_offset (pc := cMainPc + 0xfc#64) (ea := sp1 + 0x20#64) (off := 0x20#64)
    (word := 0xa9425ffe#32) (v1 := retAddr) (v2 := s23) (dq := .own 1) (rn := .sp) (rt1 := .x30) (rt2 := .x23) (rb := rb7)
    (by decide) (by decide) (fun _ => by simpa [rb7, rb6, MachineRegs.writeReg64, MachineRegs.writeGpr, h5_sp] using hsp1_16)
    (by simp [rb7, rb6, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.writeGpr, h5_sp]))
  mt_splitl []; · mt_apply hcwfc; mt_exact hMain
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hS20]; · mt_exact hS20
  mt_splitl [hS28]; · rw [show sp1 + 0x20#64 + 8#64 = sp1 + 0x28#64 by bv_omega]; mt_exact hS28
  mt_intro hR _ _
  rw [show cMainPc + 0xfc#64 + 4#64 = cMainPc + 0x100#64 by bv_omega]
  let rb8 := (rb7.writeReg64 .x30 retAddr).writeReg64 .x23 s23
  -- +0x100: add sp, sp, #0x50; +0x104: ret
  let rb9 : MachineRegs := { rb8 with sp := sp0 }
  have hev100 : evalPureWord? (cMainPc + 0x100#64) 0x910143ff#32 rb8 = some (cMainPc + 0x104#64, rb9) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x910143ff#32 = some (.addSubImm .W64 .ADD .sp .sp 0x50#12 false) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.writeReg,
      MachineRegs.writeReg64, MachineRegs.writeGpr, rb8, rb7, rb6, rb9, h5_sp, sp1,
      show (0x50#12 : BitVec 12).zeroExtend 64 = 0x50#64 from rfl,
      show sp0 - 0x50#64 + 0x50#64 = sp0 by bv_omega,
      show cMainPc + 0x100#64 + 4#64 = cMainPc + 0x104#64 by bv_omega]
  main_pure hMain hR hspec hmain_align 0x100 0x910143ff#32 hev100
  have hev104 : evalPureWord? (cMainPc + 0x104#64) 0xd65f03c0#32 rb9 = some (retAddr, rb9) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0xd65f03c0#32 = some (.ret .x30) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr,
      rb9, rb8, MachineRegs.writeReg64, MachineRegs.writeGpr]
  main_pure hMain hR hspec hmain_align 0x104 0xd65f03c0#32 hev104
  mt_specialize hRet with %rb9 hR; mt_exact hRet

/-- Shared post-copy receive step at `c_main + 0xbc..+0xcc`. -/
private theorem c_main_recv_tail
    {stop : MtState → List Arm64.Effect → Prop}
    {γs γr : Iris.GName} {sp0 retAddr s20 s19 s22 s21 s23 : BitVec 64}
    {data outTail : List (BitVec 8)} {outLen clen : Nat}
    {rb : MachineRegs} {r : ExclRes} {stk32 : List (BitVec 8)} {msg : MtMsg}
    {mainAtom : CodeAtom} {ids : MainDataIds} {pl : LinkPlacement} {mainSlice : List (BitVec 8)}
    (hspec : CMainAtomSpec mainAtom ids pl mainSlice)
    (hsp0_16 : sp0.toNat % 16 = 0)
    (hlen_le : data.length ≤ 65536) (_hout_le : outLen + clen ≤ data.length)
    (htail_len : outTail.length = 65536 - (outLen + clen)) (hstk_len : stk32.length = 32)
    (hsp : rb.sp = sp0 - 0x50#64) (hx8 : rb.x8 = BitVec.ofNat 64 clen)
    (hx19 : rb.x19 = BitVec.ofNat 64 data.length) (hx20 : rb.x20 = gChAddr)
    (hx21 : rb.x21 = BitVec.ofNat 64 outLen) (hx22 : rb.x22 = 65536#64) (hx23 : rb.x23 = gOutAddr) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt cMainPc mainSlice)) ∗
          rt.RuntimeCode ∗
          rt.Chan nMu nSeq gChAddr gChBufAddr 4 (pipeUserGhost (Extra := Extra) γs γr gDataAddr data.length) ∗
          erasedTrace ∗ regsOwnAt mainTid rb ∗ exclMonAt mainTid r ∗
          ptsToBytes (sp0 - 0x50#64 - 32#64) (.own 1) stk32 ∗
          ptsToMsg (sp0 - 0x50#64 + 8#64) (.own 1) msg ∗
          ptsToBytes gDataAddr (.own 1) data ∗
          ptsToBytes gOutAddr (.own 1) (data.take (outLen + clen) ++ outTail) ∗
          ghostHalf (Extra := Extra) γr (outLen + clen) ∗
          ptsTo64 (sp0 - 0x50#64 + 0x20#64) (.own 1) retAddr ∗ ptsTo64 (sp0 - 0x50#64 + 0x28#64) (.own 1) s23 ∗
          ptsTo64 (sp0 - 0x50#64 + 0x30#64) (.own 1) s22 ∗ ptsTo64 (sp0 - 0x50#64 + 0x38#64) (.own 1) s21 ∗
          ptsTo64 (sp0 - 0x50#64 + 0x40#64) (.own 1) s20 ∗ ptsTo64 (sp0 - 0x50#64 + 0x48#64) (.own 1) s19 ∗
          (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗ wpStop Program.pureMem stop mainTid ⊤ retAddr) ∗
          (∀ (outLen' clen' : Nat) (rb' : MachineRegs) (stk32' outTail' : List (BitVec 8)),
            ⌜outLen' + clen' ≤ data.length ∧ stk32'.length = 32 ∧
              outTail'.length = 65536 - outLen' ∧
              rb'.sp = sp0 - 0x50#64 ∧ rb'.x19 = BitVec.ofNat 64 data.length ∧
              rb'.x20 = gChAddr ∧ rb'.x21 = BitVec.ofNat 64 outLen' ∧
              rb'.x22 = 65536#64 ∧ rb'.x23 = gOutAddr⌝ -∗
            regsOwnAt mainTid rb' -∗ exclMonAt mainTid none -∗
            ptsToBytes (sp0 - 0x50#64 - 32#64) (.own 1) stk32' -∗
            ptsToMsg (sp0 - 0x50#64 + 8#64) (.own 1) (gDataAddr + BitVec.ofNat 64 outLen', BitVec.ofNat 64 clen', 0#64) -∗
            ptsToBytes gDataAddr (.own 1) data -∗
            ptsToBytes gOutAddr (.own 1) (data.take outLen' ++ outTail') -∗
            ghostHalf (Extra := Extra) γr (outLen' + clen') -∗
            ptsTo64 (sp0 - 0x50#64 + 0x20#64) (.own 1) retAddr -∗ ptsTo64 (sp0 - 0x50#64 + 0x28#64) (.own 1) s23 -∗
            ptsTo64 (sp0 - 0x50#64 + 0x30#64) (.own 1) s22 -∗ ptsTo64 (sp0 - 0x50#64 + 0x38#64) (.own 1) s21 -∗
            ptsTo64 (sp0 - 0x50#64 + 0x40#64) (.own 1) s20 -∗ ptsTo64 (sp0 - 0x50#64 + 0x48#64) (.own 1) s19 -∗
            (∀ rb'' : MachineRegs, regsOwnAt mainTid rb'' -∗ wpStop Program.pureMem stop mainTid ⊤ retAddr) -∗
            wpStop Program.pureMem stop mainTid ⊤ (cMainPc + 0x8c#64))) ⊢
      wpStop Program.pureMem stop mainTid ⊤ (cMainPc + 0xbc#64) := by
  let tid := mainTid
  let sp1 := sp0 - 0x50#64
  have hsp1_16 : sp1.toNat % 16 = 0 := mod16_sub hsp0_16 (by decide)
  have hmain_align : (pl.atomAddr mainAtom.id).toNat % 4 = 0 := by rw [hspec.addr]; decide
  mt_start as ⟨#hMain, ⟨#hRt, ⟨#hChan, ⟨#hEr,
    ⟨hR, ⟨hEx, ⟨hStk32, ⟨hMsg, ⟨hData, ⟨hOut, ⟨hGr,
    ⟨hS20, ⟨hS28, ⟨hS30, ⟨hS38, ⟨hS40, ⟨hS48, ⟨hRet, hLoop⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- +0xbc: add x1, sp, #0x8
  let rb1 : MachineRegs := { rb with x1 := sp1 + 8#64 }
  have hevbc : evalPureWord? (cMainPc + 0xbc#64) 0x910023e1#32 rb = some (cMainPc + 0xc0#64, rb1) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x910023e1#32 = some (.addSubImm .W64 .ADD .x1 .sp 8#12 false) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.writeReg,
      MachineRegs.writeReg64, MachineRegs.writeGpr, hsp, sp1, rb1,
      show (8#12 : BitVec 12).zeroExtend 64 = 8#64 from rfl,
      show cMainPc + 0xbc#64 + 4#64 = cMainPc + 0xc0#64 by bv_omega]
  main_pure hMain hR hspec hmain_align 0xbc 0x910023e1#32 hevbc
  -- +0xc0: mov x0, x20
  let rb2 : MachineRegs := { rb1 with x0 := gChAddr }
  have hevc0 : evalPureWord? (cMainPc + 0xc0#64) 0xaa1403e0#32 rb1 = some (cMainPc + 0xc4#64, rb2) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0xaa1403e0#32 = some (.logicalShift .W64 .ORR .x0 .xzr .x20 .LSL 0) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb1, rb2, hx20,
      show cMainPc + 0xc0#64 + 4#64 = cMainPc + 0xc4#64 by bv_omega]
  main_pure hMain hR hspec hmain_align 0xc0 0xaa1403e0#32 hevc0
  -- +0xc4: add x21, x8, x21
  let rb3 : MachineRegs := { rb2 with x21 := BitVec.ofNat 64 (outLen + clen) }
  have hevc4 : evalPureWord? (cMainPc + 0xc4#64) 0x8b150115#32 rb2 = some (cMainPc + 0xc8#64, rb3) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x8b150115#32 = some (.addSubShift .W64 .ADD .x21 .x8 .x21 .LSL 0) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb2, rb1, rb3, hx8, hx21,
      show BitVec.ofNat 64 clen + BitVec.ofNat 64 outLen = BitVec.ofNat 64 (outLen + clen) by bv_omega,
      show cMainPc + 0xc4#64 + 4#64 = cMainPc + 0xc8#64 by bv_omega]
  main_pure hMain hR hspec hmain_align 0xc4 0x8b150115#32 hevc4
  -- +0xc8: bl mt_chan_recv
  main_call hMain hR hspec hmain_align 0xc8 "mt_chan_recv" hspec.chanRecvSym hspec.chanRecvDef hspec.chanRecv2Ven rb3
  let rbCall : MachineRegs := { rb3 with x30 := cMainPc + 0xcc#64 }
  have hcall_sp : rbCall.sp = sp1 := by simp [rbCall, rb3, rb2, rb1, hsp, sp1]
  mt_apply (rt.chan_recv_spec (stop := stop) (tid := mainTid)
    (N_mu := nMu) (N_seq := nSeq) (E := ⊤)
    (pc := chanRecvPc) (ch := gChAddr) (buf := gChBufAddr) (out := sp1 + 8#64) (cap := 4) (oldOut := msg)
    (UserGhost := pipeUserGhost (Extra := Extra) γs γr gDataAddr data.length)
    (P_in := ghostHalf (Extra := Extra) γr (outLen + clen))
    (Q_some := fun m => iprop(∃ clen' : Nat,
      ⌜(outLen + clen) + clen' ≤ data.length ∧
        m = (gDataAddr + BitVec.ofNat 64 (outLen + clen), BitVec.ofNat 64 clen', 0#64)⌝ ∗
      ghostHalf (Extra := Extra) γr ((outLen + clen) + clen')))
    (Q_none := iprop(⌜outLen + clen = data.length⌝ ∗ ghostHalf (Extra := Extra) γr (outLen + clen)))
    (F := iprop(ptsToBytes gDataAddr (.own 1) data ∗
                ptsToBytes gOutAddr (.own 1) (data.take (outLen + clen) ++ outTail) ∗
                ptsTo64 (sp1 + 0x20#64) (.own 1) retAddr ∗ ptsTo64 (sp1 + 0x28#64) (.own 1) s23 ∗
                ptsTo64 (sp1 + 0x30#64) (.own 1) s22 ∗ ptsTo64 (sp1 + 0x38#64) (.own 1) s21 ∗
                ptsTo64 (sp1 + 0x40#64) (.own 1) s20 ∗ ptsTo64 (sp1 + 0x48#64) (.own 1) s19 ∗
                (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗ wpStop Program.pureMem stop mainTid ⊤ retAddr) ∗
                (∀ (outLen' clen' : Nat) (rb' : MachineRegs) (stk32' outTail' : List (BitVec 8)),
                  ⌜outLen' + clen' ≤ data.length ∧ stk32'.length = 32 ∧
                    outTail'.length = 65536 - outLen' ∧
                    rb'.sp = sp1 ∧ rb'.x19 = BitVec.ofNat 64 data.length ∧
                    rb'.x20 = gChAddr ∧ rb'.x21 = BitVec.ofNat 64 outLen' ∧
                    rb'.x22 = 65536#64 ∧ rb'.x23 = gOutAddr⌝ -∗
                  regsOwnAt mainTid rb' -∗ exclMonAt mainTid none -∗
                  ptsToBytes (sp1 - 32#64) (.own 1) stk32' -∗
                  ptsToMsg (sp1 + 8#64) (.own 1) (gDataAddr + BitVec.ofNat 64 outLen', BitVec.ofNat 64 clen', 0#64) -∗
                  ptsToBytes gDataAddr (.own 1) data -∗
                  ptsToBytes gOutAddr (.own 1) (data.take outLen' ++ outTail') -∗
                  ghostHalf (Extra := Extra) γr (outLen' + clen') -∗
                  ptsTo64 (sp1 + 0x20#64) (.own 1) retAddr -∗ ptsTo64 (sp1 + 0x28#64) (.own 1) s23 -∗
                  ptsTo64 (sp1 + 0x30#64) (.own 1) s22 -∗ ptsTo64 (sp1 + 0x38#64) (.own 1) s21 -∗
                  ptsTo64 (sp1 + 0x40#64) (.own 1) s20 -∗ ptsTo64 (sp1 + 0x48#64) (.own 1) s19 -∗
                  (∀ rb'' : MachineRegs, regsOwnAt mainTid rb'' -∗ wpStop Program.pureMem stop mainTid ⊤ retAddr) -∗
                  wpStop Program.pureMem stop mainTid ⊤ (cMainPc + 0x8c#64))))
    (stkBs := stk32) (rb := rbCall) (r := r)
    rfl nMu_sub_top nSeq_sub_top (by rw [hcall_sp]; exact hsp1_16)
    (by simp [rbCall, rb3, rb2]) (by simp [rbCall, rb3, rb2, rb1]) hstk_len
    (fun m q' closed => pipe_recv_some_shift m q' closed) pipe_recv_closed_shift)
  mt_splitl []; · mt_exact hRt
  mt_splitl []; · mt_exact hChan
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hStk32]; · rw [hcall_sp]; mt_exact hStk32
  mt_splitl [hMsg]; · mt_exact hMsg
  mt_splitl [hGr]; · mt_exact hGr
  mt_splitl [hData, hOut, hS20, hS28, hS30, hS38, hS40, hS48, hRet, hLoop]; · mt_frame
  mt_intro %rb4 %hpcr %stk32' %hstk32' hR hEx hStk32 hRes hF
  rw [hcall_sp, show rbCall.x30 = cMainPc + 0xcc#64 from rfl]
  mt_cases hF as ⟨hData, ⟨hOut, ⟨hS20, ⟨hS28, ⟨hS30, ⟨hS38, ⟨hS40, ⟨hS48, ⟨hRet, hLoop⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have h4_sp : rb4.sp = sp1 := by rw [hpcr.sp_eq]; exact hcall_sp
  have h4_x19 : rb4.x19 = BitVec.ofNat 64 data.length := by rw [hpcr.x19_eq]; exact hx19
  have h4_x20 : rb4.x20 = gChAddr := by rw [hpcr.x20_eq]; exact hx20
  have h4_x21 : rb4.x21 = BitVec.ofNat 64 (outLen + clen) := by rw [hpcr.x21_eq]
  have h4_x22 : rb4.x22 = 65536#64 := by rw [hpcr.x22_eq]; exact hx22
  have h4_x23 : rb4.x23 = gOutAddr := by rw [hpcr.2.2.2.2.1]; exact hx23
  -- +0xcc: cbnz w0, +0x8c
  mt_cases hRes as (hSome | hNone)
  · mt_cases hSome as ⟨%hx0_1, ⟨%m', ⟨hMsg', ⟨%clen', ⟨%hm', hGr'⟩⟩⟩⟩⟩
    obtain ⟨hle', hm'_eq⟩ := hm'
    rw [hm'_eq]
    have hevcc : evalPureWord? (cMainPc + 0xcc#64) 0x35fffe00#32 rb4 = some (cMainPc + 0x8c#64, rb4) := by
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0x35fffe00#32 = some (.cbz .W32 true .x0 (-0x40#64)) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg32,
        MachineRegs.readReg64, MachineRegs.readGpr, hx0_1]
      bv_omega
    main_pure hMain hR hspec hmain_align 0xcc 0x35fffe00#32 hevcc
    mt_apply (intro_pure_hyp (Extra := Extra)
      (⟨hle', hstk32', htail_len, h4_sp, h4_x19, h4_x20, h4_x21, h4_x22, h4_x23⟩ :
        (outLen + clen) + clen' ≤ data.length ∧ stk32'.length = 32 ∧
        outTail.length = 65536 - (outLen + clen) ∧
        rb4.sp = sp1 ∧ rb4.x19 = BitVec.ofNat 64 data.length ∧
        rb4.x20 = gChAddr ∧ rb4.x21 = BitVec.ofNat 64 (outLen + clen) ∧
        rb4.x22 = 65536#64 ∧ rb4.x23 = gOutAddr))
    mt_intro hP
    mt_specialize hLoop with %(outLen + clen) %clen' %rb4 %stk32' %outTail hP hR hEx hStk32 hMsg' hData hOut hGr' hS20 hS28 hS30 hS38 hS40 hS48 hRet
    mt_exact hLoop
  · mt_cases hNone as ⟨%hx0_0, ⟨_, ⟨%heq_len, _⟩⟩⟩
    have hevcc : evalPureWord? (cMainPc + 0xcc#64) 0x35fffe00#32 rb4 = some (cMainPc + 0xd0#64, rb4) := by
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0x35fffe00#32 = some (.cbz .W32 true .x0 (-0x40#64)) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg32,
        MachineRegs.readReg64, MachineRegs.readGpr, hx0_0]
      bv_omega
    main_pure hMain hR hspec hmain_align 0xcc 0x35fffe00#32 hevcc
    rw [heq_len, List.take_length]
    mt_apply (c_main_epilogue rt (sp0 := sp0) (retAddr := retAddr) (s20 := s20) (s19 := s19)
      (s22 := s22) (s21 := s21) (s23 := s23) (data := data) (outTail := outTail) (rb := rb4)
      hspec hsp0_16 hlen_le (by rw [← heq_len]; exact htail_len)
      h4_sp h4_x19 (by rw [h4_x21, heq_len]))
    mt_frame

private theorem c_main_recv_loop
    {stop : MtState → List Arm64.Effect → Prop}
    {γs γr : Iris.GName} {sp0 retAddr s20 s19 s22 s21 s23 : BitVec 64}
    {data : List (BitVec 8)}
    {mainAtom : CodeAtom} {ids : MainDataIds} {pl : LinkPlacement} {mainSlice : List (BitVec 8)}
    (hspec : CMainAtomSpec mainAtom ids pl mainSlice)
    (hsp0_16 : sp0.toNat % 16 = 0) (hlen_le : data.length ≤ 65536) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt cMainPc mainSlice)) ∗
          rt.RuntimeCode ∗
          rt.Chan nMu nSeq gChAddr gChBufAddr 4 (pipeUserGhost (Extra := Extra) γs γr gDataAddr data.length) ∗
          erasedTrace) ⊢
      iprop(∀ (outLen clen : Nat) (rb : MachineRegs) (stk32 outTail : List (BitVec 8)),
        ⌜outLen + clen ≤ data.length ∧ stk32.length = 32 ∧
          outTail.length = 65536 - outLen ∧
          rb.sp = sp0 - 0x50#64 ∧ rb.x19 = BitVec.ofNat 64 data.length ∧
          rb.x20 = gChAddr ∧ rb.x21 = BitVec.ofNat 64 outLen ∧
          rb.x22 = 65536#64 ∧ rb.x23 = gOutAddr⌝ -∗
        regsOwnAt mainTid rb -∗ exclMonAt mainTid none -∗
        ptsToBytes (sp0 - 0x50#64 - 32#64) (.own 1) stk32 -∗
        ptsToMsg (sp0 - 0x50#64 + 8#64) (.own 1) (gDataAddr + BitVec.ofNat 64 outLen, BitVec.ofNat 64 clen, 0#64) -∗
        ptsToBytes gDataAddr (.own 1) data -∗
        ptsToBytes gOutAddr (.own 1) (data.take outLen ++ outTail) -∗
        ghostHalf (Extra := Extra) γr (outLen + clen) -∗
        ptsTo64 (sp0 - 0x50#64 + 0x20#64) (.own 1) retAddr -∗ ptsTo64 (sp0 - 0x50#64 + 0x28#64) (.own 1) s23 -∗
        ptsTo64 (sp0 - 0x50#64 + 0x30#64) (.own 1) s22 -∗ ptsTo64 (sp0 - 0x50#64 + 0x38#64) (.own 1) s21 -∗
        ptsTo64 (sp0 - 0x50#64 + 0x40#64) (.own 1) s20 -∗ ptsTo64 (sp0 - 0x50#64 + 0x48#64) (.own 1) s19 -∗
        (∀ rb'' : MachineRegs, regsOwnAt mainTid rb'' -∗ wpStop Program.pureMem stop mainTid ⊤ retAddr) -∗
        wpStop Program.pureMem stop mainTid ⊤ (cMainPc + 0x8c#64)) := by
  let tid := mainTid
  let sp1 := sp0 - 0x50#64
  have hsp1_16 : sp1.toNat % 16 = 0 := mod16_sub hsp0_16 (by decide)
  have hmain_align : (pl.atomAddr mainAtom.id).toNat % 4 = 0 := by rw [hspec.addr]; decide
  mt_start as ⟨#hMain, ⟨#hRt, ⟨#hChan, #hEr⟩⟩⟩
  mt_loeb as IH
  mt_intro %outLen %clen %rb %stk32 %outTail %hp hR hEx hStk32 hMsg hData hOut hGr hS20 hS28 hS30 hS38 hS40 hS48 hRet
  obtain ⟨hout_le, hstk_len, htail_len, hsp, hx19, hx20, hx21, hx22, hx23⟩ := hp
  rw [ptsToMsg_def]
  mt_cases hMsg as ⟨hM0, ⟨hM1, hM2⟩⟩
  rw [show sp1 + 8#64 + 8#64 = sp1 + 0x10#64 by bv_omega]
  -- +0x8c: ldr x8, [sp, #0x10]
  have hcw8c := codeWord_of_atom_noReloc (Extra := Extra) hspec.real (off := 0x8c) (w := 0xf9400be8#32)
    (by decide) (by rw [hspec.bytes]; decide +kernel)
    (cmain_reloc_none hspec.relocs (by simp [cMainRelocs])) (by rw [hspec.bytes]; decide +kernel)
  rw [hspec.addr] at hcw8c
  mt_apply (wpStop_ldr64_offset (pc := cMainPc + 0x8c#64) (ea := sp1 + 0x10#64) (off := 0x10#64)
    (word := 0xf9400be8#32) (v := BitVec.ofNat 64 clen) (rn := .sp) (rt := .x8) (dq := .own 1) (rb := rb)
    (by decide) (by decide) (fun _ => by rw [hsp]; exact hsp1_16) (by simp [MachineRegs.readReg64, hsp, sp1]))
  mt_splitl []; · mt_apply hcw8c; mt_exact hMain
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM1]; · mt_exact hM1
  mt_intro hR hM1
  rw [show cMainPc + 0x8c#64 + 4#64 = cMainPc + 0x90#64 by bv_omega]
  let rb1 := rb.writeReg64 .x8 (BitVec.ofNat 64 clen)
  -- +0x90: sub x9, x22, x21 (later-stripping step to eliminate ▷ on IH)
  let rb2 : MachineRegs := { rb1 with x9 := BitVec.ofNat 64 (65536 - outLen) }
  have hev90 : evalPureWord? (cMainPc + 0x90#64) 0xcb1502c9#32 rb1 = some (cMainPc + 0x94#64, rb2) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0xcb1502c9#32 = some (.addSubShift .W64 .SUB .x9 .x22 .x21 .LSL 0) by decide]
    have hsub_bv : 65536#64 - BitVec.ofNat 64 outLen = BitVec.ofNat 64 (65536 - outLen) := by bv_omega
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb1, rb2, hx22, hx21, hsub_bv,
      show cMainPc + 0x90#64 + 4#64 = cMainPc + 0x94#64 by bv_omega]
  have hst90 := wpStop_atom_pure_later (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (tid := mainTid) (E := ⊤) (off := 0x90) (w := 0xcb1502c9#32) hspec.real hmain_align
    (by decide) (by rw [hspec.bytes]; decide +kernel)
    (cmain_reloc_none hspec.relocs (by simp [cMainRelocs])) (by rw [hspec.bytes]; decide +kernel)
    (by rw [hspec.addr]; exact hev90)
  rw [hspec.addr] at hst90
  mt_apply hst90; mt_splitl []; · mt_exact hMain
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_modintro; mt_intro hR
  -- +0x94: cmp x8, x9; +0x98: b.hi +0x108 (not taken)
  let ps := AtomSep.subPState (BitVec.ofNat 64 clen) (BitVec.ofNat 64 (65536 - outLen))
  let rb3 : MachineRegs := { rb2 with pstate := ps }
  have hev94 : evalPureWord? (cMainPc + 0x94#64) 0xeb09011f#32 rb2 = some (cMainPc + 0x98#64, rb3) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0xeb09011f#32 = some (.addSubShift .W64 .SUBS .xzr .x8 .x9 .LSL 0) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, MachineRegs.setPState, rb2, rb1, rb3, ps,
      show cMainPc + 0x94#64 + 4#64 = cMainPc + 0x98#64 by bv_omega]
  main_pure hMain hR hspec hmain_align 0x94 0xeb09011f#32 hev94
  have hhi_false : ConditionHolds .HI rb3.pstate = false := by
    change ConditionHolds .HI ps = false
    dsimp only [ps]; rw [AtomSep.conditionHolds_HI_subPState]
    simp only [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hev98 : evalPureWord? (cMainPc + 0x98#64) 0x54000388#32 rb3 = some (cMainPc + 0x9c#64, rb3) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x54000388#32 = some (.bCond .HI 0x70#64) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, hhi_false,
      show cMainPc + 0x98#64 + 4#64 = cMainPc + 0x9c#64 by bv_omega]
  main_pure hMain hR hspec hmain_align 0x98 0x54000388#32 hev98
  -- +0x9c: cbz x8, +0xbc
  by_cases hclen0 : clen = 0
  · subst hclen0
    have hev9c : evalPureWord? (cMainPc + 0x9c#64) 0xb4000108#32 rb3 = some (cMainPc + 0xbc#64, rb3) := by
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0xb4000108#32 = some (.cbz .W64 false .x8 0x20#64) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
        rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr,
        show cMainPc + 0x9c#64 + 0x20#64 = cMainPc + 0xbc#64 by bv_omega]
    main_pure hMain hR hspec hmain_align 0x9c 0xb4000108#32 hev9c
    have hpack : iprop(ptsTo64 (Extra := Extra) (sp1 + 8#64) (.own 1) (gDataAddr + BitVec.ofNat 64 outLen) ∗
        ptsTo64 (sp1 + 0x10#64) (.own 1) (BitVec.ofNat 64 0) ∗
        ptsTo64 (sp1 + 8#64 + 16#64) (.own 1) 0#64) ⊢
        ptsToMsg (sp1 + 8#64) (.own 1) (gDataAddr + BitVec.ofNat 64 outLen, BitVec.ofNat 64 0, 0#64) := by
      rw [ptsToMsg_def, show sp1 + 8#64 + 8#64 = sp1 + 0x10#64 by bv_omega]
    mt_apply (entails_cut hpack); mt_splitl [hM0, hM1, hM2]; · mt_frame
    mt_intro hMsg
    mt_apply (c_main_recv_tail rt (γs := γs) (γr := γr) (sp0 := sp0) (retAddr := retAddr)
      (s20 := s20) (s19 := s19) (s22 := s22) (s21 := s21) (s23 := s23)
      (data := data) (outTail := outTail) (outLen := outLen) (clen := 0)
      (rb := rb3) (r := none) (stk32 := stk32)
      (msg := (gDataAddr + BitVec.ofNat 64 outLen, BitVec.ofNat 64 0, 0#64))
      hspec hsp0_16 hlen_le hout_le (by simpa using htail_len) hstk_len
      (by simpa [rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr] using hsp)
      (by simp [rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr])
      (by simpa [rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr] using hx19)
      (by simpa [rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr] using hx20)
      (by simpa [rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr] using hx21)
      (by simpa [rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr] using hx22)
      (by simpa [rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr] using hx23))
    simp only [Nat.add_zero]; mt_frame
  · have hclen_pos : 0 < clen := Nat.pos_of_ne_zero hclen0
    have hclen_ne0 : BitVec.ofNat 64 clen ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : clen < 2 ^ 64)] at this; omega
    have hev9c : evalPureWord? (cMainPc + 0x9c#64) 0xb4000108#32 rb3 = some (cMainPc + 0xa0#64, rb3) := by
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0xb4000108#32 = some (.cbz .W64 false .x8 0x20#64) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
        rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr, beq_false_of_ne hclen_ne0,
        show cMainPc + 0x9c#64 + 4#64 = cMainPc + 0xa0#64 by bv_omega]
    main_pure hMain hR hspec hmain_align 0x9c 0xb4000108#32 hev9c
    -- +0xa0: ldr x9, [sp, #0x8]
    have hcwa0 := codeWord_of_atom_noReloc (Extra := Extra) hspec.real (off := 0xa0) (w := 0xf94007e9#32)
      (by decide) (by rw [hspec.bytes]; decide +kernel)
      (cmain_reloc_none hspec.relocs (by simp [cMainRelocs])) (by rw [hspec.bytes]; decide +kernel)
    rw [hspec.addr] at hcwa0
    mt_apply (wpStop_ldr64_offset (pc := cMainPc + 0xa0#64) (ea := sp1 + 8#64) (off := 8#64)
      (word := 0xf94007e9#32) (v := gDataAddr + BitVec.ofNat 64 outLen) (rn := .sp) (rt := .x9) (dq := .own 1) (rb := rb3)
      (by decide) (by decide)
      (fun _ => by simpa [rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr, hsp, sp1] using hsp1_16)
      (by simp [rb3, rb2, rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.writeGpr, hsp, sp1]))
    mt_splitl []; · mt_apply hcwa0; mt_exact hMain
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hM0]; · mt_exact hM0
    mt_intro hR hM0
    rw [show cMainPc + 0xa0#64 + 4#64 = cMainPc + 0xa4#64 by bv_omega]
    let rb4 := rb3.writeReg64 .x9 (gDataAddr + BitVec.ofNat 64 outLen)
    have hpack : iprop(ptsTo64 (Extra := Extra) (sp1 + 8#64) (.own 1) (gDataAddr + BitVec.ofNat 64 outLen) ∗
        ptsTo64 (sp1 + 0x10#64) (.own 1) (BitVec.ofNat 64 clen) ∗
        ptsTo64 (sp1 + 8#64 + 16#64) (.own 1) 0#64) ⊢
        ptsToMsg (sp1 + 8#64) (.own 1) (gDataAddr + BitVec.ofNat 64 outLen, BitVec.ofNat 64 clen, 0#64) := by
      rw [ptsToMsg_def, show sp1 + 8#64 + 8#64 = sp1 + 0x10#64 by bv_omega]
    mt_apply (entails_cut hpack); mt_splitl [hM0, hM1, hM2]; · mt_frame
    mt_intro hMsg
    -- +0xa4: add x10, x23, x21; +0xa8: mov x11, x8
    let rb5 : MachineRegs := { rb4 with x10 := gOutAddr + BitVec.ofNat 64 outLen }
    have heva4 : evalPureWord? (cMainPc + 0xa4#64) 0x8b1502ea#32 rb4 = some (cMainPc + 0xa8#64, rb5) := by
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0x8b1502ea#32 = some (.addSubShift .W64 .ADD .x10 .x23 .x21 .LSL 0) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubNoCarry,
        AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
        MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb4, rb3, rb2, rb1, rb5, hx23, hx21,
        show cMainPc + 0xa4#64 + 4#64 = cMainPc + 0xa8#64 by bv_omega]
    main_pure hMain hR hspec hmain_align 0xa4 0x8b1502ea#32 heva4
    let rb6 : MachineRegs := { rb5 with x11 := BitVec.ofNat 64 clen }
    have heva8 : evalPureWord? (cMainPc + 0xa8#64) 0xaa0803eb#32 rb5 = some (cMainPc + 0xac#64, rb6) := by
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0xaa0803eb#32 = some (.logicalShift .W64 .ORR .x11 .xzr .x8 .LSL 0) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
        AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
        MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb5, rb4, rb3, rb2, rb1, rb6,
        show cMainPc + 0xa8#64 + 4#64 = cMainPc + 0xac#64 by bv_omega]
    main_pure hMain hR hspec hmain_align 0xa8 0xaa0803eb#32 heva8
    -- Extract copyLoopWords at cMainPc + 0xac#64
    have hcopyCode : ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt cMainPc mainSlice)) ⊢
        codeWords (cMainPc + 0xac#64) copyLoopWords := by
      have h0 := codeWord_of_atom_noReloc (Extra := Extra) hspec.real (off := 0xac) (w := 0x3840152c#32)
        (by decide) (by rw [hspec.bytes]; decide +kernel)
        (cmain_reloc_none hspec.relocs (by simp [cMainRelocs])) (by rw [hspec.bytes]; decide +kernel)
      have h1 := codeWord_of_atom_noReloc (Extra := Extra) hspec.real (off := 0xb0) (w := 0xf100056b#32)
        (by decide) (by rw [hspec.bytes]; decide +kernel)
        (cmain_reloc_none hspec.relocs (by simp [cMainRelocs])) (by rw [hspec.bytes]; decide +kernel)
      have h2 := codeWord_of_atom_noReloc (Extra := Extra) hspec.real (off := 0xb4) (w := 0x3800154c#32)
        (by decide) (by rw [hspec.bytes]; decide +kernel)
        (cmain_reloc_none hspec.relocs (by simp [cMainRelocs])) (by rw [hspec.bytes]; decide +kernel)
      have h3 := codeWord_of_atom_noReloc (Extra := Extra) hspec.real (off := 0xb8) (w := 0x54ffffa1#32)
        (by decide) (by rw [hspec.bytes]; decide +kernel)
        (cmain_reloc_none hspec.relocs (by simp [cMainRelocs])) (by rw [hspec.bytes]; decide +kernel)
      rw [hspec.addr] at h0 h1 h2 h3
      simp only [copyLoopWords, codeWords_cons, codeWords_nil]
      rw [show cMainPc + 0xac#64 + 4#64 = cMainPc + 0xb0#64 by bv_omega,
          show cMainPc + 0xb0#64 + 4#64 = cMainPc + 0xb4#64 by bv_omega,
          show cMainPc + 0xb4#64 + 4#64 = cMainPc + 0xb8#64 by bv_omega]
      mt_start as #hC
      mt_splitl []; · mt_apply h0; mt_exact hC
      mt_splitl []; · mt_apply h1; mt_exact hC
      mt_splitl []; · mt_apply h2; mt_exact hC
      mt_splitl []; · mt_apply h3; mt_exact hC
      mt_frame
    -- Split gData and gOut around [outLen, outLen + clen)
    have hdata_split := ptsToBytes_split_mid (Extra := Extra) (addr := gDataAddr) (dq := .own 1) (bs := data)
      (off := outLen) (n := clen) hout_le (by omega)
    have hout_split := ptsToBytes_split_mid (Extra := Extra) (addr := gOutAddr) (dq := .own 1)
      (bs := data.take outLen ++ outTail) (off := outLen) (n := clen)
      (by simp [htail_len]; omega) (by simp [htail_len]; omega)
    have htake_out : (data.take outLen ++ outTail).take outLen = data.take outLen := by
      rw [List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_self]
    have hdrop_out : (data.take outLen ++ outTail).drop outLen = outTail := by
      rw [List.drop_append_of_le_length (by simp; omega)]
      simp
    have hdrop_out2 : (data.take outLen ++ outTail).drop (outLen + clen) = outTail.drop clen := by
      rw [← List.drop_drop, hdrop_out]
    rw [htake_out, hdrop_out, hdrop_out2] at hout_split
    have hdata_out_join := ptsToBytes_split_mid (Extra := Extra) (addr := gOutAddr) (dq := .own 1)
      (bs := data.take (outLen + clen) ++ outTail.drop clen) (off := outLen) (n := clen)
      (by simp [htail_len]; omega) (by simp [htail_len]; omega)
    have hjoin_take : (data.take (outLen + clen) ++ outTail.drop clen).take outLen = data.take outLen := by
      rw [List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_eq_left (Nat.le_add_right ..)]
    have hjoin_mid : ((data.take (outLen + clen) ++ outTail.drop clen).drop outLen).take clen =
        (data.drop outLen).take clen := by
      rw [List.drop_append_of_le_length (by simp; omega)]
      have hlen_t : (data.take (outLen + clen)).length = outLen + clen := by simp; omega
      rw [List.take_append_of_le_length (by simp [hlen_t]), List.drop_take, Nat.add_sub_cancel_left,
          List.take_take, Nat.min_self]
    have hjoin_rest : (data.take (outLen + clen) ++ outTail.drop clen).drop (outLen + clen) =
        outTail.drop clen := by
      rw [List.drop_append_of_le_length (by simp; omega)]
      simp
    rw [hjoin_take, hjoin_mid, hjoin_rest] at hdata_out_join
    mt_apply (entails_cut (show ptsToBytes (Extra := Extra) gDataAddr (.own 1) data ⊢ _ by rw [hdata_split]))
    mt_splitl [hData]; · mt_exact hData
    mt_intro hDsp; mt_cases hDsp as ⟨hDpre, ⟨hDmid, hDpost⟩⟩
    mt_apply (entails_cut (show ptsToBytes (Extra := Extra) gOutAddr (.own 1) (data.take outLen ++ outTail) ⊢ _ by rw [hout_split]))
    mt_splitl [hOut]; · mt_exact hOut
    mt_intro hOsp; mt_cases hOsp as ⟨hOpre, ⟨hOmid, hOpost⟩⟩
    let srcChunk := (data.drop outLen).take clen
    let dstChunk := outTail.take clen
    have hsrc_len : srcChunk.length = clen := by simp [srcChunk]; omega
    have hdst_len : dstChunk.length = clen := by simp [dstChunk, htail_len]; omega
    mt_apply (copy_loop_spec (Extra := Extra) (prog := Program.pureMem) (stop := stop)
      (tid := mainTid) (E := ⊤) (loopPc := cMainPc + 0xac#64)
      (src := gDataAddr + BitVec.ofNat 64 outLen) (dst := gOutAddr + BitVec.ofNat 64 outLen)
      (dq := .own 1) srcChunk dstChunk rb6 none (by decide)
      (fun h => by simp [h] at hsrc_len; omega) (by omega) (by omega)
      (by simp [rb6, rb5, rb4, MachineRegs.writeReg64, MachineRegs.writeGpr])
      (by simp [rb6, rb5]) (by simp [rb6, hsrc_len]))
    mt_splitl []; · mt_apply hcopyCode; mt_exact hMain
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hDmid]; · mt_exact hDmid
    mt_splitl [hOmid]; · mt_exact hOmid
    mt_intro %rb7 %hp7 hR hEx hDmid hOmid
    rw [show cMainPc + 0xac#64 + 16#64 = cMainPc + 0xbc#64 by bv_omega]
    mt_apply (entails_cut (show iprop(ptsToBytes (Extra := Extra) gDataAddr (.own 1) (data.take outLen) ∗
        ptsToBytes (gDataAddr + BitVec.ofNat 64 outLen) (.own 1) ((data.drop outLen).take clen) ∗
        ptsToBytes (gDataAddr + BitVec.ofNat 64 (outLen + clen)) (.own 1) (data.drop (outLen + clen))) ⊢
        ptsToBytes gDataAddr (.own 1) data by rw [← hdata_split]))
    mt_splitl [hDpre, hDmid, hDpost]; · mt_frame
    mt_intro hData
    mt_apply (entails_cut (show iprop(ptsToBytes (Extra := Extra) gOutAddr (.own 1) (data.take outLen) ∗
        ptsToBytes (gOutAddr + BitVec.ofNat 64 outLen) (.own 1) ((data.drop outLen).take clen) ∗
        ptsToBytes (gOutAddr + BitVec.ofNat 64 (outLen + clen)) (.own 1) (outTail.drop clen)) ⊢
        ptsToBytes gOutAddr (.own 1) (data.take (outLen + clen) ++ outTail.drop clen) by rw [← hdata_out_join]))
    mt_splitl [hOpre, hOmid, hOpost]; · mt_frame
    mt_intro hOut
    mt_apply (c_main_recv_tail rt (γs := γs) (γr := γr) (sp0 := sp0) (retAddr := retAddr)
      (s20 := s20) (s19 := s19) (s22 := s22) (s21 := s21) (s23 := s23)
      (data := data) (outTail := outTail.drop clen) (outLen := outLen) (clen := clen)
      (rb := rb7) (r := none) (stk32 := stk32)
      (msg := (gDataAddr + BitVec.ofNat 64 outLen, BitVec.ofNat 64 clen, 0#64))
      hspec hsp0_16 hlen_le hout_le (by simp [htail_len]; omega) hstk_len
      (by rw [hp7.1.sp_eq]; simpa [rb6, rb5, rb4, rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr] using hsp)
      (by rw [hp7.2]; simp [rb6, rb5, rb4, rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr])
      (by rw [hp7.1.x19_eq]; simpa [rb6, rb5, rb4, rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr] using hx19)
      (by rw [hp7.1.x20_eq]; simpa [rb6, rb5, rb4, rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr] using hx20)
      (by rw [hp7.1.x21_eq]; simpa [rb6, rb5, rb4, rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr] using hx21)
      (by rw [hp7.1.x22_eq]; simpa [rb6, rb5, rb4, rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr] using hx22)
      (by rw [hp7.1.2.2.2.2.1]; simpa [rb6, rb5, rb4, rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr] using hx23))
    mt_frame

/-- Parametric specification for `c_main` over any sealed `MiniThreadRTIface` and placement. -/
public theorem c_main_spec
    {stop : MtState → List Arm64.Effect → Prop}
    {rb : MachineRegs} {stdin stkBs : List (BitVec 8)}
    {prodAtom mainAtom : CodeAtom} {ids : MainDataIds} {pl : LinkPlacement}
    {prodSlice mainSlice : List (BitVec 8)}
    (hprodSpec : ProducerAtomSpec prodAtom ids.gChId pl prodSlice)
    (hspec : CMainAtomSpec mainAtom ids pl mainSlice)
    (hsp_16 : rb.sp.toNat % 16 = 0) (hstk_len : stkBs.length = 112) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt prodPc prodSlice)) ∗
          ownMtFrag (atTid mainTid (fragCodeAt cMainPc mainSlice)) ∗
          rt.RuntimeCode ∗
          singleThread (.own 1) ∗ erasedTrace ∗
          regsOwnAt mainTid rb ∗ exclMonAt mainTid none ∗
          tpidrOwnAt mainTid .discard 0#64 ∗
          ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
          ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
          ownMtFrag (atTid mainTid (fragStdin stdin)) ∗
          ptsToBytes (rb.sp - 112#64) (.own 1) stkBs ∗
          ptsToBytes gChAddr (.own 1) (List.replicate 40 0#8) ∗
          ptsToBytes gDataAddr (.own 1) (List.replicate 65536 0#8) ∗
          ptsToBytes gChBufAddr (.own 1) (List.replicate 96 0#8) ∗
          ptsToBytes gCtxAddr (.own 1) (List.replicate 16 0#8) ∗
          ptsToBytes gStackAddr (.own 1) (List.replicate 8192 0#8) ∗
          ptsToBytes gOutAddr (.own 1) (List.replicate 65536 0#8) ∗
          (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗ wpStop Program.pureMem stop mainTid ⊤ rb.x30)) ⊢
      wpStop Program.pureMem stop mainTid ⊤ cMainPc := by
  let tid := mainTid
  let sp0 := rb.sp
  let sp1 := sp0 - 0x50#64
  have hsp1_16 : sp1.toNat % 16 = 0 := mod16_sub hsp_16 (by decide)
  have hmain_align : (pl.atomAddr mainAtom.id).toNat % 4 = 0 := by rw [hspec.addr]; decide
  have hstk_split := ptsToBytes_split_at (Extra := Extra) (sp0 - 112#64) (.own 1) stkBs 32 (by omega) (by omega)
  rw [show rb.sp - 112#64 = sp0 - 112#64 from rfl, hstk_split,
      show sp0 - 112#64 = sp1 - 32#64 by dsimp only [sp1]; bv_omega,
      show (sp1 - 32#64) + 32#64 = sp1 by bv_omega]
  mt_start as ⟨#hProd, ⟨#hMain, ⟨#hRt,
    ⟨hSingle, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hIn, ⟨⟨hStk32, hFrame⟩,
    ⟨hCh, ⟨hData, ⟨hChBuf, ⟨hCtx, ⟨hWStk, ⟨hOut, hRet⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut (ptsToBytes_split_frame80 (Extra := Extra) (sp := sp1) (bs := stkBs.drop 32) (by simp only [List.length_drop, hstk_len])))
  mt_splitl [hFrame]; · mt_exact hFrame
  mt_intro hFr; mt_cases hFr as ⟨%m0, ⟨%v4, ⟨%v5, ⟨%v6, ⟨%v7, ⟨%v8, ⟨%v9,
    ⟨hMsg, ⟨hS20, ⟨hS28, ⟨hS30, ⟨hS38, ⟨hS40, hS48⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- +0x00: sub sp, sp, #0x50
  let rb1 : MachineRegs := { rb with sp := sp1 }
  have hev00 : evalPureWord? (cMainPc + BitVec.ofNat 64 0) 0xd10143ff#32 rb = some (cMainPc + 4#64, rb1) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0xd10143ff#32 = some (.addSubImm .W64 .SUB .sp .sp 0x50#12 false) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.writeReg,
      MachineRegs.writeReg64, rb1, sp1, sp0, show (0x50#12 : BitVec 12).zeroExtend 64 = 0x50#64 from rfl]
  have hst00 := wpStop_atom_pure (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (tid := mainTid) (E := ⊤) (off := 0) (w := 0xd10143ff#32) hspec.real hmain_align
    (by decide) (by rw [hspec.bytes]; decide +kernel)
    (cmain_reloc_none hspec.relocs (by simp [cMainRelocs])) (by rw [hspec.bytes]; decide +kernel)
    (by rw [hspec.addr]; exact hev00)
  rw [hspec.addr, BitVec.add_zero] at hst00
  mt_apply hst00; mt_splitl []; · mt_exact hMain
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  -- +0x04: stp x20, x19, [sp, #0x40]
  have hcw04 := codeWord_of_atom_noReloc (Extra := Extra) hspec.real (off := 4) (w := 0xa9044ff4#32)
    (by decide) (by rw [hspec.bytes]; decide +kernel)
    (cmain_reloc_none hspec.relocs (by simp [cMainRelocs])) (by rw [hspec.bytes]; decide +kernel)
  rw [hspec.addr] at hcw04
  mt_apply (wpStop_stp64_offset (pc := cMainPc + 4#64) (ea := sp1 + 0x40#64) (off := 0x40#64)
    (word := 0xa9044ff4#32) (old1 := v8) (old2 := v9) (rn := .sp) (rt1 := .x20) (rt2 := .x19) (rb := rb1) (r := none)
    (by decide) (by decide) (fun _ => hsp1_16) (by simp [rb1, MachineRegs.readReg64]))
  mt_splitl []; · mt_apply hcw04; mt_exact hMain
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hS40]; · mt_exact hS40
  mt_splitl [hS48]; · rw [show sp1 + 0x40#64 + 8#64 = sp1 + 0x48#64 by bv_omega]; mt_exact hS48
  mt_intro hR hEx hS40 hS48
  rw [show cMainPc + 4#64 + 4#64 = cMainPc + 8#64 by bv_omega]
  -- +0x08..+0x0c: adrp/add x20, g_data
  main_adrp hMain hR hspec hmain_align 8 20#32 (.atom ids.gDataId 0) 0 hspec.gData .x20 rb1
  let rb2 := rb1.writeReg64 .x20 gDataAddr
  -- +0x10: mov x0, x20; +0x14: mov w1, #0x10000
  let rb3 : MachineRegs := { rb2 with x0 := gDataAddr }
  have hev10 : evalPureWord? (cMainPc + 0x10#64) 0xaa1403e0#32 rb2 = some (cMainPc + 0x14#64, rb3) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0xaa1403e0#32 = some (.logicalShift .W64 .ORR .x0 .xzr .x20 .LSL 0) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb2, rb3,
      show cMainPc + 0x10#64 + 4#64 = cMainPc + 0x14#64 by bv_omega]
  main_pure hMain hR hspec hmain_align 0x10 0xaa1403e0#32 hev10
  let rb4 : MachineRegs := { rb3 with x1 := 65536#64 }
  have hev14 : evalPureWord? (cMainPc + 0x14#64) 0x52a00021#32 rb3 = some (cMainPc + 0x18#64, rb4) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x52a00021#32 = some (.moveWide .W32 .MOVZ .x1 1#16 16) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure, MachineRegs.writeReg,
      MachineRegs.writeReg64, MachineRegs.writeGpr, rb4, show cMainPc + 0x14#64 + 4#64 = cMainPc + 0x18#64 by bv_omega]
  main_pure hMain hR hspec hmain_align 0x14 0x52a00021#32 hev14
  -- +0x18: stp x30, x23, [sp, #0x20]; +0x1c: stp x22, x21, [sp, #0x30]
  have hcw18 := codeWord_of_atom_noReloc (Extra := Extra) hspec.real (off := 0x18) (w := 0xa9025ffe#32)
    (by decide) (by rw [hspec.bytes]; decide +kernel)
    (cmain_reloc_none hspec.relocs (by simp [cMainRelocs])) (by rw [hspec.bytes]; decide +kernel)
  rw [hspec.addr] at hcw18
  mt_apply (wpStop_stp64_offset (pc := cMainPc + 0x18#64) (ea := sp1 + 0x20#64) (off := 0x20#64)
    (word := 0xa9025ffe#32) (old1 := v4) (old2 := v5) (rn := .sp) (rt1 := .x30) (rt2 := .x23) (rb := rb4) (r := none)
    (by decide) (by decide)
    (fun _ => by simpa [rb4, rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr] using hsp1_16)
    (by simp [rb4, rb3, rb2, rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.writeGpr]))
  mt_splitl []; · mt_apply hcw18; mt_exact hMain
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hS20]; · mt_exact hS20
  mt_splitl [hS28]; · rw [show sp1 + 0x20#64 + 8#64 = sp1 + 0x28#64 by bv_omega]; mt_exact hS28
  mt_intro hR hEx hS20 hS28
  rw [show cMainPc + 0x18#64 + 4#64 = cMainPc + 0x1c#64 by bv_omega]
  have hcw1c := codeWord_of_atom_noReloc (Extra := Extra) hspec.real (off := 0x1c) (w := 0xa90357f6#32)
    (by decide) (by rw [hspec.bytes]; decide +kernel)
    (cmain_reloc_none hspec.relocs (by simp [cMainRelocs])) (by rw [hspec.bytes]; decide +kernel)
  rw [hspec.addr] at hcw1c
  mt_apply (wpStop_stp64_offset (pc := cMainPc + 0x1c#64) (ea := sp1 + 0x30#64) (off := 0x30#64)
    (word := 0xa90357f6#32) (old1 := v6) (old2 := v7) (rn := .sp) (rt1 := .x22) (rt2 := .x21) (rb := rb4) (r := none)
    (by decide) (by decide)
    (fun _ => by simpa [rb4, rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr] using hsp1_16)
    (by simp [rb4, rb3, rb2, rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.writeGpr]))
  mt_splitl []; · mt_apply hcw1c; mt_exact hMain
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hS30]; · mt_exact hS30
  mt_splitl [hS38]; · rw [show sp1 + 0x30#64 + 8#64 = sp1 + 0x38#64 by bv_omega]; mt_exact hS38
  mt_intro hR hEx hS30 hS38
  rw [show cMainPc + 0x1c#64 + 4#64 = cMainPc + 0x20#64 by bv_omega]
  -- +0x20: bl mt_read_stdin_limit
  main_call hMain hR hspec hmain_align 0x20 "mt_read_stdin_limit" hspec.readSym hspec.readDef hspec.readVen rb4
  let rbCall1 : MachineRegs := { rb4 with x30 := cMainPc + 0x24#64 }
  let data : List (BitVec 8) := stdin.take 65536
  have hdata_le : data.length ≤ 65536 := by dsimp only [data]; rw [List.length_take]; exact Nat.min_le_left _ _
  have hread_spec := rt.read_stdin_limit_spec (stop := stop) (tid := mainTid) (E := ⊤)
    (buf := gDataAddr) (rb := rbCall1)
    (rem := stdin) (oldBuf := List.replicate 65536 0#8) (limit := 65536) (r := none)
    (by simp [rbCall1, rb4, rb3]) (by simp [rbCall1, rb4])
    (by rw [List.length_replicate]) (by decide) (by rw [List.length_replicate]; decide)
  dsimp only at hread_spec
  mt_apply hread_spec
  mt_splitl []; · mt_exact hRt
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hIn]; · mt_exact hIn
  mt_splitl [hData]; · mt_exact hData
  mt_splitl [hEx]; · mt_exact hEx
  mt_intro %rb5 %hp5 hR _ hData hEx
  rw [show rbCall1.x30 = cMainPc + 0x24#64 from rfl]
  have h5_sp : rb5.sp = sp1 := by
    rw [hp5.1.sp_eq]; simp [rbCall1, rb4, rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr]
  have h5_x20 : rb5.x20 = gDataAddr := by
    rw [hp5.1.x20_eq]; simp [rbCall1, rb4, rb3, rb2, MachineRegs.writeReg64, MachineRegs.writeGpr]
  have h5_x0 : rb5.x0 = BitVec.ofNat 64 data.length := hp5.2
  rw [ptsToBytes_append gDataAddr (.own 1) data _ (by rw [List.length_drop, List.length_replicate]; omega)]
  mt_cases hData as ⟨hData, _⟩
  -- +0x24..+0x40: mt_chan_init(&g_ch, g_ch_buf, 4)
  main_adrp hMain hR hspec hmain_align 0x24 21#32 (.atom ids.gChId 0) 0 hspec.gCh .x21 rb5
  let rb6 := rb5.writeReg64 .x21 gChAddr
  let rb7 : MachineRegs := { rb6 with x19 := BitVec.ofNat 64 data.length }
  have hev2c : evalPureWord? (cMainPc + 0x2c#64) 0xaa0003f3#32 rb6 = some (cMainPc + 0x30#64, rb7) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0xaa0003f3#32 = some (.logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb6, rb7, h5_x0,
      show cMainPc + 0x2c#64 + 4#64 = cMainPc + 0x30#64 by bv_omega]
  main_pure hMain hR hspec hmain_align 0x2c 0xaa0003f3#32 hev2c
  main_adrp hMain hR hspec hmain_align 0x30 1#32 (.atom ids.gChBufId 0) 0 hspec.gChBuf .x1 rb7
  let rb8 := rb7.writeReg64 .x1 gChBufAddr
  let rb9 : MachineRegs := { rb8 with x0 := gChAddr }
  have hev38 : evalPureWord? (cMainPc + 0x38#64) 0xaa1503e0#32 rb8 = some (cMainPc + 0x3c#64, rb9) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0xaa1503e0#32 = some (.logicalShift .W64 .ORR .x0 .xzr .x21 .LSL 0) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb8, rb7, rb6, rb9,
      show cMainPc + 0x38#64 + 4#64 = cMainPc + 0x3c#64 by bv_omega]
  main_pure hMain hR hspec hmain_align 0x38 0xaa1503e0#32 hev38
  let rb10 : MachineRegs := { rb9 with x2 := 4#64 }
  have hev3c : evalPureWord? (cMainPc + 0x3c#64) 0x52800082#32 rb9 = some (cMainPc + 0x40#64, rb10) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x52800082#32 = some (.moveWide .W32 .MOVZ .x2 4#16 0) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure, MachineRegs.writeReg,
      MachineRegs.writeReg64, MachineRegs.writeGpr, rb10, show cMainPc + 0x3c#64 + 4#64 = cMainPc + 0x40#64 by bv_omega]
  main_pure hMain hR hspec hmain_align 0x3c 0x52800082#32 hev3c
  main_call hMain hR hspec hmain_align 0x40 "mt_chan_init" hspec.chanInitSym hspec.chanInitDef hspec.chanInitVen rb10
  let rbCall2 : MachineRegs := { rb10 with x30 := cMainPc + 0x44#64 }
  mt_apply (rt.chan_init_spec (stop := stop) (tid := mainTid) (E := ⊤)
    (pc := chanInitPc) (ch := gChAddr) (buf := gChBufAddr) (cap := 4)
    (bs := List.replicate 40 0#8) (rb := rbCall2) (r := none) (F := iprop(emp))
    rfl (by simp [rbCall2, rb10, rb9])
    (by simp [rbCall2, rb10, rb9, rb8, MachineRegs.writeReg64, MachineRegs.writeGpr])
    (by simp [rbCall2, rb10]) (by simp))
  mt_splitl []; · mt_exact hRt
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hCh]; · mt_exact hCh
  mt_splitl []; · mt_frame
  mt_intro hR hEx hChInit _
  rw [show rbCall2.x30 = cMainPc + 0x44#64 from rfl]
  -- Allocate (γs, γr) and sealed rt.Chan (move into persistent context via entails_cut)
  mt_apply (entails_cut (pipeUserGhost_alloc_fupd (Extra := Extra) ⊤ gDataAddr data.length))
  mt_splitl []; · mt_frame
  mt_intro hUGa; mt_mod hUGa as hUG; mt_cases hUG as ⟨%γs, ⟨%γr, ⟨hUG0, ⟨hGs, hGr⟩⟩⟩⟩
  mt_apply (entails_cut (rt.chan_alloc nMu nSeq ⊤ (ch := gChAddr) (buf := gChBufAddr) (cap := 4)
    (bufBs := List.replicate 96 0#8) (pipeUserGhost (Extra := Extra) γs γr gDataAddr data.length)
    nMu_disj_nSeq (by decide) (by decide) (by decide) (by decide) (by simp)))
  mt_splitl [hChInit, hChBuf, hUG0]; · mt_frame
  mt_intro hChA; mt_mod hChA as hChanS
  mt_apply (entails_cut (BIBase.Entails.rfl (P := rt.Chan nMu nSeq gChAddr gChBufAddr 4 (pipeUserGhost (Extra := Extra) γs γr gDataAddr data.length))))
  mt_splitl [hChanS]; · mt_exact hChanS
  mt_intro #hChan
  -- +0x44..+0x60: write g_ctx and spawn producer_fn
  main_adrp hMain hR hspec hmain_align 0x44 1#32 (.atom ids.gCtxId 0) 0 hspec.gCtx .x1 rbCall2
  let rb11 := rbCall2.writeReg64 .x1 gCtxAddr
  main_adrp hMain hR hspec hmain_align 0x4c 0#32 (.sym "producer_fn" false) 0 hspec.prodTarget .x0 rb11
  let rb12 := rb11.writeReg64 .x0 prodPc
  main_adrp hMain hR hspec hmain_align 0x54 2#32 (.atom ids.gStackId 0) 8192 hspec.gStackTopRes .x2 rb12
  let rb13 := rb12.writeReg64 .x2 gStackTop
  mt_apply (entails_cut (ptsToBytes_split_8_8 (Extra := Extra) (addr := gCtxAddr) (bs := List.replicate 16 0#8) (by simp)))
  mt_splitl [hCtx]; · mt_exact hCtx
  mt_intro hCtx'; mt_cases hCtx' as ⟨%c0, ⟨%c1, ⟨hCtx0, hCtx1⟩⟩⟩
  have hcw5c := codeWord_of_atom_noReloc (Extra := Extra) hspec.real (off := 0x5c) (w := 0xa9004c34#32)
    (by decide) (by rw [hspec.bytes]; decide +kernel)
    (cmain_reloc_none hspec.relocs (by simp [cMainRelocs])) (by rw [hspec.bytes]; decide +kernel)
  rw [hspec.addr] at hcw5c
  mt_apply (wpStop_stp64_offset (pc := cMainPc + 0x5c#64) (ea := gCtxAddr) (off := 0#64)
    (word := 0xa9004c34#32) (old1 := c0) (old2 := c1) (rn := .x1) (rt1 := .x20) (rt2 := .x19) (rb := rb13) (r := none)
    (by decide) (by decide) (fun h => by cases h)
    (by simp [rb13, rb12, rb11, MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg64, MachineRegs.writeGpr]))
  mt_splitl []; · mt_apply hcw5c; mt_exact hMain
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hCtx0]; · mt_exact hCtx0
  mt_splitl [hCtx1]; · mt_exact hCtx1
  mt_intro hR hEx hCtx0 hCtx1
  rw [show cMainPc + 0x5c#64 + 4#64 = cMainPc + 0x60#64 by bv_omega]
  have h13_x20 : rb13.readReg64 .x20 = gDataAddr := by
    simpa [rb13, rb12, rb11, rbCall2, rb10, rb9, rb8, rb7, rb6,
      MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg64, MachineRegs.writeGpr] using h5_x20
  have h13_x19 : rb13.readReg64 .x19 = BitVec.ofNat 64 data.length := by
    simp [rb13, rb12, rb11, rbCall2, rb10, rb9, rb8, rb7,
      MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg64, MachineRegs.writeGpr]
  rw [h13_x20, h13_x19]
  main_call hMain hR hspec hmain_align 0x60 "mt_spawn" hspec.spawnSym hspec.spawnDef hspec.spawnVen rb13
  let rbCall3 : MachineRegs := { rb13 with x30 := cMainPc + 0x64#64 }
  have hst_sub : gStackTop - BitVec.ofNat 64 8192 = gStackAddr := by decide
  mt_apply (rt.spawn_spec_ret (stop := stop) (tid := mainTid) (E := ⊤)
    (fn := prodPc) (arg := gCtxAddr) (stackTop := gStackTop)
    (stackSize := 8192) (stackBytes := List.replicate 8192 0#8)
    (rb := rbCall3) (r := none) (dq := .discard) (tp := 0#64) (sas := {}) (sm := 0#64)
    (P_child := iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt prodPc prodSlice)) ∗
                      rt.RuntimeCode ∗
                      rt.Chan nMu nSeq gChAddr gChBufAddr 4 (pipeUserGhost (Extra := Extra) γs γr gDataAddr data.length) ∗
                      ptsTo64 gCtxAddr (.own 1) gDataAddr ∗
                      ptsTo64 (gCtxAddr + 8#64) (.own 1) (BitVec.ofNat 64 data.length) ∗
                      ghostHalf (Extra := Extra) γs (0, false)))
    (F := iprop(ownMtFrag (atTid mainTid (fragCodeAt cMainPc mainSlice)) ∗
                rt.RuntimeCode ∗
                rt.Chan nMu nSeq gChAddr gChBufAddr 4 (pipeUserGhost (Extra := Extra) γs γr gDataAddr data.length) ∗
                ptsToBytes (sp1 - 32#64) (.own 1) (stkBs.take 32) ∗
                ptsToMsg (sp1 + 8#64) (.own 1) m0 ∗
                ptsToBytes gDataAddr (.own 1) data ∗
                ptsToBytes gOutAddr (.own 1) (List.replicate 65536 0#8) ∗
                ghostHalf (Extra := Extra) γr 0 ∗
                ptsTo64 (sp1 + 0x20#64) (.own 1) (rb4.readReg64 .x30) ∗
                ptsTo64 (sp1 + 0x20#64 + 8#64) (.own 1) (rb4.readReg64 .x23) ∗
                ptsTo64 (sp1 + 0x30#64) (.own 1) (rb4.readReg64 .x22) ∗
                ptsTo64 (sp1 + 0x30#64 + 8#64) (.own 1) (rb4.readReg64 .x21) ∗
                ptsTo64 (sp1 + 0x40#64) (.own 1) (rb1.readReg64 .x20) ∗
                ptsTo64 (sp1 + 0x40#64 + 8#64) (.own 1) (rb1.readReg64 .x19) ∗
                (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗ wpStop Program.pureMem stop mainTid ⊤ rb.x30)))
    (by decide) (by decide) (by decide) (by rw [List.length_replicate])
    (by simp [rbCall3, rb13, rb12, MachineRegs.writeReg64, MachineRegs.writeGpr])
    (by simp [rbCall3, rb13, rb12, rb11, MachineRegs.writeReg64, MachineRegs.writeGpr])
    (by simp [rbCall3, rb13, MachineRegs.writeReg64, MachineRegs.writeGpr]) (by decide)
    (fun rb14 hpcr14 => by
      change iprop(_ ∗ _) ⊢ wpStop Program.pureMem stop mainTid ⊤ (cMainPc + 0x64#64)
      mt_start as ⟨_, ⟨hR, ⟨hEx, ⟨_, ⟨_, ⟨_, ⟨#hEr, hF⟩⟩⟩⟩⟩⟩⟩
      mt_cases hF as ⟨#hMain, ⟨#hRt, ⟨#hChan,
        ⟨hStk32, ⟨hMsg, ⟨hData, ⟨hOut, ⟨hGr, ⟨hS20, ⟨hS28, ⟨hS30, ⟨hS38, ⟨hS40, ⟨hS48, hRet⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      rw [show sp1 + 0x20#64 + 8#64 = sp1 + 0x28#64 by bv_omega,
          show sp1 + 0x30#64 + 8#64 = sp1 + 0x38#64 by bv_omega,
          show sp1 + 0x40#64 + 8#64 = sp1 + 0x48#64 by bv_omega]
      have h14_sp : rb14.sp = sp1 := by
        rw [hpcr14.sp_eq]
        simpa [rbCall3, rb13, rb12, rb11, rbCall2, rb10, rb9, rb8, rb7, rb6,
          MachineRegs.writeReg64, MachineRegs.writeGpr] using h5_sp
      have h14_x19 : rb14.x19 = BitVec.ofNat 64 data.length := by
        rw [hpcr14.x19_eq]; simp [rbCall3, rb13, rb12, rb11, rbCall2, rb10, rb9, rb8, rb7,
          MachineRegs.writeReg64, MachineRegs.writeGpr]
      have h14_x21 : rb14.x21 = gChAddr := by
        rw [hpcr14.x21_eq]; simp [rbCall3, rb13, rb12, rb11, rbCall2, rb10, rb9, rb8, rb7, rb6,
          MachineRegs.writeReg64, MachineRegs.writeGpr]
      -- +0x64..+0x6c: first mt_chan_recv(&g_ch, &msg)
      let rb15 : MachineRegs := { rb14 with x1 := sp1 + 8#64 }
      have hev64 : evalPureWord? (cMainPc + 0x64#64) 0x910023e1#32 rb14 = some (cMainPc + 0x68#64, rb15) := by
        dsimp only [evalPureWord?]
        rw [show Arm64.decode 0x910023e1#32 = some (.addSubImm .W64 .ADD .x1 .sp 8#12 false) by decide]
        simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
          AtomSep.applyOptPState, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.writeReg,
          MachineRegs.writeReg64, MachineRegs.writeGpr, h14_sp, rb15,
          show (8#12 : BitVec 12).zeroExtend 64 = 8#64 from rfl,
          show cMainPc + 0x64#64 + 4#64 = cMainPc + 0x68#64 by bv_omega]
      main_pure hMain hR hspec hmain_align 0x64 0x910023e1#32 hev64
      let rb16 : MachineRegs := { rb15 with x0 := gChAddr }
      have hev68 : evalPureWord? (cMainPc + 0x68#64) 0xaa1503e0#32 rb15 = some (cMainPc + 0x6c#64, rb16) := by
        dsimp only [evalPureWord?]
        rw [show Arm64.decode 0xaa1503e0#32 = some (.logicalShift .W64 .ORR .x0 .xzr .x21 .LSL 0) by decide]
        simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
          AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
          MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb15, rb16, h14_x21,
          show cMainPc + 0x68#64 + 4#64 = cMainPc + 0x6c#64 by bv_omega]
      main_pure hMain hR hspec hmain_align 0x68 0xaa1503e0#32 hev68
      main_call hMain hR hspec hmain_align 0x6c "mt_chan_recv" hspec.chanRecvSym hspec.chanRecvDef hspec.chanRecv1Ven rb16
      let rbCall4 : MachineRegs := { rb16 with x30 := cMainPc + 0x70#64 }
      have hcall4_sp : rbCall4.sp = sp1 := by simp [rbCall4, rb16, rb15, h14_sp]
      mt_apply (rt.chan_recv_spec (stop := stop) (tid := mainTid)
        (N_mu := nMu) (N_seq := nSeq) (E := ⊤)
        (pc := chanRecvPc) (ch := gChAddr) (buf := gChBufAddr) (out := sp1 + 8#64) (cap := 4) (oldOut := m0)
        (UserGhost := pipeUserGhost (Extra := Extra) γs γr gDataAddr data.length)
        (P_in := ghostHalf (Extra := Extra) γr 0)
        (Q_some := fun m => iprop(∃ clen : Nat,
          ⌜0 + clen ≤ data.length ∧
            m = (gDataAddr + BitVec.ofNat 64 0, BitVec.ofNat 64 clen, 0#64)⌝ ∗
          ghostHalf (Extra := Extra) γr (0 + clen)))
        (Q_none := iprop(⌜0 = data.length⌝ ∗ ghostHalf (Extra := Extra) γr 0))
        (F := iprop(ptsToBytes gDataAddr (.own 1) data ∗
                    ptsToBytes gOutAddr (.own 1) (List.replicate 65536 0#8) ∗
                    ptsTo64 (sp1 + 0x20#64) (.own 1) (rb4.readReg64 .x30) ∗
                    ptsTo64 (sp1 + 0x28#64) (.own 1) (rb4.readReg64 .x23) ∗
                    ptsTo64 (sp1 + 0x30#64) (.own 1) (rb4.readReg64 .x22) ∗
                    ptsTo64 (sp1 + 0x38#64) (.own 1) (rb4.readReg64 .x21) ∗
                    ptsTo64 (sp1 + 0x40#64) (.own 1) (rb1.readReg64 .x20) ∗
                    ptsTo64 (sp1 + 0x48#64) (.own 1) (rb1.readReg64 .x19) ∗
                    (∀ rb' : MachineRegs, regsOwnAt mainTid rb' -∗ wpStop Program.pureMem stop mainTid ⊤ rb.x30)))
        (stkBs := stkBs.take 32) (rb := rbCall4) (r := none)
        rfl nMu_sub_top nSeq_sub_top (by rw [hcall4_sp]; exact hsp1_16)
        (by simp [rbCall4, rb16]) (by simp [rbCall4, rb16, rb15])
        (by simp only [List.length_take, hstk_len]; omega)
        (fun m q' closed => pipe_recv_some_shift m q' closed) pipe_recv_closed_shift)
      mt_splitl []; · mt_exact hRt
      mt_splitl []; · mt_exact hChan
      mt_splitl []; · mt_exact hEr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hEx]; · mt_exact hEx
      mt_splitl [hStk32]; · rw [hcall4_sp]; mt_exact hStk32
      mt_splitl [hMsg]; · mt_exact hMsg
      mt_splitl [hGr]; · mt_exact hGr
      mt_splitl [hData, hOut, hS20, hS28, hS30, hS38, hS40, hS48, hRet]; · mt_frame
      mt_intro %rb17 %hpcr17 %stk32' %hstk32' hR hEx hStk32 hRes hF'
      rw [hcall4_sp, show rbCall4.x30 = cMainPc + 0x70#64 from rfl]
      mt_cases hF' as ⟨hData, ⟨hOut, ⟨hS20, ⟨hS28, ⟨hS30, ⟨hS38, ⟨hS40, ⟨hS48, hRet⟩⟩⟩⟩⟩⟩⟩⟩
      have h17_sp : rb17.sp = sp1 := by rw [hpcr17.sp_eq]; exact hcall4_sp
      have h17_x19 : rb17.x19 = BitVec.ofNat 64 data.length := by rw [hpcr17.x19_eq]; exact h14_x19
      -- +0x70: mov x21, xzr
      let rb18 : MachineRegs := { rb17 with x21 := 0#64 }
      have hev70 : evalPureWord? (cMainPc + 0x70#64) 0xaa1f03f5#32 rb17 = some (cMainPc + 0x74#64, rb18) := by
        dsimp only [evalPureWord?]
        rw [show Arm64.decode 0xaa1f03f5#32 = some (.logicalShift .W64 .ORR .x21 .xzr .xzr .LSL 0) by decide]
        simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
          AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64, MachineRegs.readReg, MachineRegs.readReg64,
          MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb18,
          show cMainPc + 0x70#64 + 4#64 = cMainPc + 0x74#64 by bv_omega]
      main_pure hMain hR hspec hmain_align 0x70 0xaa1f03f5#32 hev70
      have hret_eq : rb4.readReg64 .x30 = rb.x30 := rfl
      rw [hret_eq]
      -- +0x74: cbz w0, +0xd0
      mt_cases hRes as (hSome | hNone)
      · mt_cases hSome as ⟨%hx0_1, ⟨%m1, ⟨hMsg1, ⟨%clen, ⟨%hm1, hGr1⟩⟩⟩⟩⟩
        obtain ⟨hclen_le, hm1_eq⟩ := hm1
        rw [hm1_eq]
        have hev74 : evalPureWord? (cMainPc + 0x74#64) 0x340002e0#32 rb18 = some (cMainPc + 0x78#64, rb18) := by
          dsimp only [evalPureWord?]
          rw [show Arm64.decode 0x340002e0#32 = some (.cbz .W32 false .x0 0x5c#64) by decide]
          simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg32,
            MachineRegs.readReg64, MachineRegs.readGpr, rb18, hx0_1]
          bv_omega
        main_pure hMain hR hspec hmain_align 0x74 0x340002e0#32 hev74
        main_adrp hMain hR hspec hmain_align 0x78 20#32 (.atom ids.gChId 0) 0 hspec.gCh .x20 rb18
        let rb19 := rb18.writeReg64 .x20 gChAddr
        let rb20 : MachineRegs := { rb19 with x22 := 65536#64 }
        have hev80 : evalPureWord? (cMainPc + 0x80#64) 0x52a00036#32 rb19 = some (cMainPc + 0x84#64, rb20) := by
          dsimp only [evalPureWord?]
          rw [show Arm64.decode 0x52a00036#32 = some (.moveWide .W32 .MOVZ .x22 1#16 16) by decide]
          simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure, MachineRegs.writeReg,
            MachineRegs.writeReg64, MachineRegs.writeGpr, rb20, show cMainPc + 0x80#64 + 4#64 = cMainPc + 0x84#64 by bv_omega]
        main_pure hMain hR hspec hmain_align 0x80 0x52a00036#32 hev80
        main_adrp hMain hR hspec hmain_align 0x84 23#32 (.atom ids.gOutId 0) 0 hspec.gOut .x23 rb20
        let rb21 := rb20.writeReg64 .x23 gOutAddr
        mt_apply (entails_cut (c_main_recv_loop rt (stop := stop) (γs := γs) (γr := γr)
          (sp0 := sp0) (retAddr := rb.x30) (s20 := rb1.readReg64 .x20) (s19 := rb1.readReg64 .x19)
          (s22 := rb4.readReg64 .x22) (s21 := rb4.readReg64 .x21) (s23 := rb4.readReg64 .x23)
          (data := data) hspec hsp_16 hdata_le))
        mt_splitl []; · mt_frame
        mt_intro hLoop
        mt_apply (intro_pure_hyp (Extra := Extra)
          (⟨hclen_le, hstk32', by rw [List.length_replicate],
            by simpa [rb21, rb20, rb19, rb18, MachineRegs.writeReg64, MachineRegs.writeGpr] using h17_sp,
            by simpa [rb21, rb20, rb19, rb18, MachineRegs.writeReg64, MachineRegs.writeGpr] using h17_x19,
            by simp [rb21, rb20, rb19, MachineRegs.writeReg64, MachineRegs.writeGpr],
            by simp [rb21, rb20, rb19, rb18, MachineRegs.writeReg64, MachineRegs.writeGpr],
            by simp [rb21, rb20, MachineRegs.writeReg64, MachineRegs.writeGpr],
            by simp [rb21, MachineRegs.writeReg64, MachineRegs.writeGpr]⟩ :
            0 + clen ≤ data.length ∧ stk32'.length = 32 ∧
            (List.replicate 65536 (0#8)).length = 65536 - 0 ∧
            rb21.sp = sp1 ∧ rb21.x19 = BitVec.ofNat 64 data.length ∧
            rb21.x20 = gChAddr ∧ rb21.x21 = BitVec.ofNat 64 0 ∧
            rb21.x22 = 65536#64 ∧ rb21.x23 = gOutAddr))
        mt_intro hP
        mt_specialize hLoop with %0 %clen %rb21 %stk32' %(List.replicate 65536 0#8) hP hR hEx hStk32 hMsg1 hData hOut hGr1 hS20 hS28 hS30 hS38 hS40 hS48 hRet
        mt_exact hLoop
      · mt_cases hNone as ⟨%hx0_0, ⟨_, ⟨%h0_eq_len, _⟩⟩⟩
        have hdata_nil : data = [] := List.eq_nil_of_length_eq_zero h0_eq_len.symm
        have hev74 : evalPureWord? (cMainPc + 0x74#64) 0x340002e0#32 rb18 = some (cMainPc + 0xd0#64, rb18) := by
          dsimp only [evalPureWord?]
          rw [show Arm64.decode 0x340002e0#32 = some (.cbz .W32 false .x0 0x5c#64) by decide]
          simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg32,
            MachineRegs.readReg64, MachineRegs.readGpr, rb18, hx0_0]
          bv_omega
        main_pure hMain hR hspec hmain_align 0x74 0x340002e0#32 hev74
        rw [show List.replicate 65536 (0#8) = data ++ List.replicate 65536 0#8 by rw [hdata_nil]; rfl]
        mt_apply (c_main_epilogue rt (sp0 := sp0) (retAddr := rb.x30) (s20 := rb1.readReg64 .x20)
          (s19 := rb1.readReg64 .x19) (s22 := rb4.readReg64 .x22) (s21 := rb4.readReg64 .x21)
          (s23 := rb4.readReg64 .x23) (data := data) (outTail := List.replicate 65536 0#8) (rb := rb18)
          hspec hsp_16 hdata_le (by rw [List.length_replicate, hdata_nil]; rfl)
          (by simpa [rb18] using h17_sp) (by simpa [rb18] using h17_x19) (by simp [rb18, ← h0_eq_len]))
        mt_frame)
    (fun childTid childRb stackBytes' _ hx0' hsp' _ hlen' => by
      mt_start as ⟨#hRetChild, ⟨⟨#hProd', ⟨#hRt', ⟨#hChan',
        ⟨hCtx0', ⟨hCtx1', hGs'⟩⟩⟩⟩⟩, ⟨_, ⟨hStk', ⟨hCR', ⟨hCEx', ⟨_, ⟨_, ⟨_, #hEr'⟩⟩⟩⟩⟩⟩⟩⟩⟩
      rw [hst_sub]
      mt_apply (producer_fn_spec rt (stop := stop) (tid := childTid) (γs := γs) (γr := γr)
        (len := data.length) (rb := childRb) (stkBs := stackBytes')
        hprodSpec hdata_le hx0' hsp' hlen')
      mt_frame))
  mt_splitl []; · mt_exact hRt
  mt_splitl [hSingle]; · mt_apply (BI.or_intro_l (P := singleThread (Extra := Extra) (.own 1)) (Q := multiThreaded)); mt_exact hSingle
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hTp]; · mt_exact hTp
  mt_splitl [hSas]; · mt_exact hSas
  mt_splitl [hSm]; · mt_exact hSm
  mt_splitl []; · mt_exact hEr
  mt_splitl [hWStk]; · rw [hst_sub]; mt_exact hWStk
  mt_splitl [hCtx0, hCtx1, hGs]
  · mt_splitl []; · mt_exact hProd
    mt_splitl []; · mt_exact hRt
    mt_splitl []; · mt_exact hChan
    mt_splitl [hCtx0]; · mt_exact hCtx0
    mt_splitl [hCtx1]; · mt_exact hCtx1
    mt_exact hGs
  mt_splitl []; · mt_exact hMain
  mt_splitl []; · mt_exact hRt
  mt_splitl []; · mt_exact hChan
  mt_splitl [hStk32]; · mt_exact hStk32
  mt_splitl [hMsg]; · mt_exact hMsg
  mt_splitl [hData]; · mt_exact hData
  mt_splitl [hOut]; · mt_exact hOut
  mt_splitl [hGr]; · mt_exact hGr
  mt_splitl [hS20]; · mt_exact hS20
  mt_splitl [hS28]; · mt_exact hS28
  mt_splitl [hS30]; · mt_exact hS30
  mt_splitl [hS38]; · mt_exact hS38
  mt_splitl [hS40]; · mt_exact hS40
  mt_splitl [hS48]; · mt_exact hS48
  mt_exact hRet

end ParametricMain

end CaseStudies.MiniThreadRT.Proofs.Programs.GoroutinePipe
