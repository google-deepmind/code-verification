/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
public import CaseStudies.MiniThreadRT.Proofs.Programs.GoroutinePipeHelpers
import ProofLib.Arm64.Object.ElfSlice

/-!
# Parametric Producer Thread Proof (`producer_fn`) for `goroutine_pipe`

Proves `producer_fn_spec` parametrically over an abstract sealed runtime
`rt : MiniThreadRTIface Extra goroutinePipeAddrs` and abstract `LinkPlacement`, without
importing `Runtime/Impl.lean`, `Generated/*`, or `ProofLib.Process.FastElf`.
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.GoroutinePipe

open Arm64 Arm64.Process
open AtomSep.MtIris AtomSep.ObjLink
open AtomSep (MachineRegs fragCodeAt)
open ProofLib.Arm64.Concurrent.Lib ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT.Proofs.Runtime
open Iris Iris.BI

/-! ## 1. `producer_fn` Machine-Word Template & Relocation Bundle -/

@[expose] public def producerFnWords : List (BitVec 32) :=
  [ 0xf81c0ffe#32, 0xa90257f6#32, 0xf9400415#32, 0xa9015ff8#32
  , 0xa9034ff4#32, 0xb4000295#32, 0xf9400013#32, 0xaa1f03f6#32
  , 0xaa1f03f7#32, 0x52802018#32, 0x90000014#32, 0x91000294#32
  , 0xeb1802bf#32, 0xaa1403e0#32, 0xaa1303e1#32, 0x9a9832a8#32
  , 0xaa1f03e3#32, 0x910402f7#32, 0x8b160102#32, 0x94000000#32
  , 0xeb1502ff#32, 0x91040318#32, 0xd10402d6#32, 0x91040273#32
  , 0x54fffe83#32, 0xa9434ff4#32, 0x90000000#32, 0x91000000#32
  , 0xa94257f6#32, 0xa9415ff8#32, 0xf84407fe#32, 0x14000000#32 ]

@[expose] public def producerFnRelocs (gChId : AtomId) : List RelocSite :=
  [ { offset := 0x28, kind := .adrpHi21, target := .atom gChId 0, addend := 0 }
  , { offset := 0x2c, kind := .addLo12,  target := .atom gChId 0, addend := 0 }
  , { offset := 0x4c, kind := .call26,   target := .sym "mt_chan_send" false, addend := 0 }
  , { offset := 0x68, kind := .adrpHi21, target := .atom gChId 0, addend := 0 }
  , { offset := 0x6c, kind := .addLo12,  target := .atom gChId 0, addend := 0 }
  , { offset := 0x7c, kind := .jump26,   target := .sym "mt_chan_close" false, addend := 0 } ]

/-- Realization & placement side-conditions for `producer_fn`. -/
public structure ProducerAtomSpec (atom : CodeAtom) (gChId : AtomId)
    (pl : LinkPlacement) (slice : List (BitVec 8)) : Prop where
  real : codeAtomRealizesSlice atom pl slice = true
  bytes : atom.bytes = wordsToBytes producerFnWords
  relocs : atom.relocs = producerFnRelocs gChId
  addr : pl.atomAddr atom.id = prodPc
  gCh : pl.resolveTarget (.atom gChId 0) 0 = gChAddr
  sendSym : pl.symAddr "mt_chan_send" = chanSendPc
  closeSym : pl.symAddr "mt_chan_close" = chanClosePc
  sendDef : pl.isUndefWeakTarget (.sym "mt_chan_send" false) = false
  closeDef : pl.isUndefWeakTarget (.sym "mt_chan_close" false) = false
  sendVen : pl.veneerAt atom.id 0x4c = none
  closeVen : pl.veneerAt atom.id 0x7c = none

private theorem producer_reloc_none {atom : CodeAtom} {gChId : AtomId}
    (hrel : atom.relocs = producerFnRelocs gChId) {off : Nat}
    (hne : off ≠ 0x28 ∧ off ≠ 0x2c ∧ off ≠ 0x4c ∧ off ≠ 0x68 ∧ off ≠ 0x6c ∧ off ≠ 0x7c) :
    relocSiteAt atom.relocs off = none := by
  rw [hrel]
  rcases hne with ⟨h1, h2, h3, h4, h5, h6⟩
  simp only [producerFnRelocs, relocSiteAt, List.find?_cons, List.find?_nil,
    beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2),
    beq_false_of_ne (Ne.symm h3), beq_false_of_ne (Ne.symm h4),
    beq_false_of_ne (Ne.symm h5), beq_false_of_ne (Ne.symm h6)]

private theorem producer_adrp28 {atom : CodeAtom} {gChId : AtomId}
    (hbytes : atom.bytes = wordsToBytes producerFnWords)
    (hrel : atom.relocs = producerFnRelocs gChId) :
    relaxableAdrpAddAt atom 0x28 =
      some (20#32, { offset := 0x28, kind := .adrpHi21, target := .atom gChId 0, addend := 0 }) := by
  have hw0 : Arm64.word32OfBytesLE atom.bytes 0x28 = 0x90000014#32 := by rw [hbytes]; decide +kernel
  have hw1 : Arm64.word32OfBytesLE atom.bytes 0x2c = 0x91000294#32 := by rw [hbytes]; decide +kernel
  unfold relaxableAdrpAddAt
  rw [hrel, hw0, hw1]
  simp [producerFnRelocs, relocSiteAt, isAdrpWord, isAddImm64Word]

private theorem producer_adrp68 {atom : CodeAtom} {gChId : AtomId}
    (hbytes : atom.bytes = wordsToBytes producerFnWords)
    (hrel : atom.relocs = producerFnRelocs gChId) :
    relaxableAdrpAddAt atom 0x68 =
      some (0#32, { offset := 0x68, kind := .adrpHi21, target := .atom gChId 0, addend := 0 }) := by
  have hw0 : Arm64.word32OfBytesLE atom.bytes 0x68 = 0x90000000#32 := by rw [hbytes]; decide +kernel
  have hw1 : Arm64.word32OfBytesLE atom.bytes 0x6c = 0x91000000#32 := by rw [hbytes]; decide +kernel
  unfold relaxableAdrpAddAt
  rw [hrel, hw0, hw1]
  simp [producerFnRelocs, relocSiteAt, isAdrpWord, isAddImm64Word]

private theorem producer_call4c_rel {atom : CodeAtom} {gChId : AtomId}
    (hrel : atom.relocs = producerFnRelocs gChId) :
    relocSiteAt atom.relocs 0x4c =
      some { offset := 0x4c, kind := .call26, target := .sym "mt_chan_send" false, addend := 0 } := by
  rw [hrel]; simp [producerFnRelocs, relocSiteAt]

private theorem producer_call4c_np {atom : CodeAtom} {gChId : AtomId}
    (hrel : atom.relocs = producerFnRelocs gChId) :
    isInRelaxablePair atom 0x4c = false := by
  unfold isInRelaxablePair isRelaxableSecondWord relaxableAdrpAddAt
    relaxableGotPairAt relaxableTlsIePairAt
  simp [hrel, producerFnRelocs, relocSiteAt]

private theorem producer_jmp7c_rel {atom : CodeAtom} {gChId : AtomId}
    (hrel : atom.relocs = producerFnRelocs gChId) :
    relocSiteAt atom.relocs 0x7c =
      some { offset := 0x7c, kind := .jump26, target := .sym "mt_chan_close" false, addend := 0 } := by
  rw [hrel]; simp [producerFnRelocs, relocSiteAt]

private theorem producer_jmp7c_np {atom : CodeAtom} {gChId : AtomId}
    (hrel : atom.relocs = producerFnRelocs gChId) :
    isInRelaxablePair atom 0x7c = false := by
  unfold isInRelaxablePair isRelaxableSecondWord relaxableAdrpAddAt
    relaxableGotPairAt relaxableTlsIePairAt
  simp [hrel, producerFnRelocs, relocSiteAt]

local macro "prod_pure" hCode:ident hR:ident hspec:ident halign:ident off:term:max w:term:max hev:term:max : tactic => do
  let extraId := Lean.mkIdent `Extra
  let stopId := Lean.mkIdent `stop
  let tidId := Lean.mkIdent `tid
  let hErId := Lean.mkIdent `hEr
  let hRPat ← `(mtPat| $hR:ident)
  `(tactic| (
    have hst_ := wpStop_atom_pure (Extra := $extraId) (prog := Program.pureMem) (stop := $stopId) (tid := $tidId) (E := ⊤)
      (off := $off) (w := $w) ($hspec).real $halign
      (by decide) (by rw [($hspec).bytes]; decide +kernel)
      (producer_reloc_none ($hspec).relocs (by decide))
      (by rw [($hspec).bytes]; decide +kernel)
      (by rw [($hspec).addr]; exact $hev)
    rw [($hspec).addr] at hst_
    mt_apply hst_; mt_splitl []; · mt_exact $hCode
    mt_splitl []; · mt_exact $hErId
    mt_splitl [$hR]; · mt_exact $hR
    mt_intro $hRPat))

/-! ## 2. Parametric Proofs for `producer_fn` (`+0x00..+0x7c`) -/

section ParametricProducer
variable {Extra : Nat → Iris.GFunctor}
variable [InConstG Extra (GhostVarUR (Nat × Bool))] [InConstG Extra (GhostVarUR Nat)]
variable (rt : MiniThreadRTIface Extra goroutinePipeAddrs)

private theorem producer_fn_epilogue
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {γs γr : Iris.GName} {len : Nat}
    {sp0 retAddr s20 s19 s22 s21 s24 s23 : BitVec 64}
    {rb : MachineRegs} {r : ExclRes}
    {atom : CodeAtom} {gChId : AtomId} {pl : LinkPlacement} {prodSlice : List (BitVec 8)}
    (hspec : ProducerAtomSpec atom gChId pl prodSlice)
    (hsp0_16 : sp0.toNat % 16 = 0)
    (hsp : rb.sp = sp0 - 64#64) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt prodPc prodSlice)) ∗
          rt.RuntimeCode ∗
          rt.Chan nMu nSeq gChAddr gChBufAddr 4 (pipeUserGhost (Extra := Extra) γs γr gDataAddr len) ∗
          erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsTo64 (sp0 - 64#64) (.own 1) retAddr ∗
          ptsTo64 (sp0 - 64#64 + 0x10#64) (.own 1) s24 ∗ ptsTo64 (sp0 - 64#64 + 0x18#64) (.own 1) s23 ∗
          ptsTo64 (sp0 - 64#64 + 0x20#64) (.own 1) s22 ∗ ptsTo64 (sp0 - 64#64 + 0x28#64) (.own 1) s21 ∗
          ptsTo64 (sp0 - 64#64 + 0x30#64) (.own 1) s20 ∗ ptsTo64 (sp0 - 64#64 + 0x38#64) (.own 1) s19 ∗
          ghostHalf (Extra := Extra) γs (len, false) ∗
          (∀ rb' : MachineRegs, (regsOwnAt tid rb' ∗ erasedTrace) -∗ wpStop Program.pureMem stop tid ⊤ retAddr)) ⊢
      wpStop Program.pureMem stop tid ⊤ (prodPc + 0x64#64) := by
  let sp1 := sp0 - 64#64
  have hsp1_16 : sp1.toNat % 16 = 0 := mod16_sub hsp0_16 (by decide)
  have hprod_align : (pl.atomAddr atom.id).toNat % 4 = 0 := by rw [hspec.addr]; decide
  mt_start as ⟨#hProd, ⟨#hRt, ⟨#hChan, ⟨#hEr,
    ⟨hR, ⟨hEx, ⟨hS0, ⟨hS10, ⟨hS18, ⟨hS20, ⟨hS28, ⟨hS30, ⟨hS38, ⟨hGs, hRet⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- +0x64: ldp x20, x19, [sp, #0x30]
  have hcw64 := codeWord_of_atom_noReloc (Extra := Extra) hspec.real (off := 0x64) (w := 0xa9434ff4#32)
    (by decide) (by rw [hspec.bytes]; decide +kernel)
    (producer_reloc_none hspec.relocs (by decide)) (by rw [hspec.bytes]; decide +kernel)
  rw [hspec.addr] at hcw64
  mt_apply (wpStop_ldp64_offset (pc := prodPc + 0x64#64) (ea := sp1 + 0x30#64) (off := 0x30#64)
    (word := 0xa9434ff4#32) (v1 := s20) (v2 := s19) (dq := .own 1) (rn := .sp) (rt1 := .x20) (rt2 := .x19) (rb := rb)
    (by decide) (by decide) (fun _ => by rw [hsp]; exact hsp1_16) (by simp [MachineRegs.readReg64, hsp, sp1]))
  mt_splitl []; · mt_apply hcw64; mt_exact hProd
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hS30]; · mt_exact hS30
  mt_splitl [hS38]; · rw [show sp1 + 0x30#64 + 8#64 = sp1 + 0x38#64 by bv_omega]; mt_exact hS38
  mt_intro hR hS30 hS38
  rw [show prodPc + 0x64#64 + 4#64 = prodPc + 0x68#64 by bv_omega]
  let rb1 := (rb.writeReg64 .x20 s20).writeReg64 .x19 s19
  -- +0x68..+0x6c: adrp/add x0, g_ch
  have hadrp68 := wpStop_atom_adrpAdd (Extra := Extra) (prog := Program.pureMem) (stop := stop) (tid := tid) (E := ⊤)
    (off := 0x68) (rdBits := 0#32)
    (r1 := { offset := 0x68, kind := .adrpHi21, target := .atom gChId 0, addend := 0 })
    (rd := .x0) (rb := rb1) hspec.real hprod_align
    (producer_adrp68 hspec.bytes hspec.relocs)
    (by rw [hspec.bytes]; decide +kernel) (by rw [hspec.bytes]; decide +kernel)
    (by rw [hspec.bytes]; decide +kernel) (by rw [hspec.bytes]; decide +kernel)
    (by rw [hspec.bytes]; decide +kernel) (by decide +kernel) (by decide) (by decide)
  dsimp only at hadrp68
  rw [hspec.addr, hspec.gCh] at hadrp68
  mt_apply hadrp68; mt_splitl []; · mt_exact hProd
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  let rb2 := rb1.writeReg64 .x0 gChAddr
  -- +0x70: ldp x22, x21, [sp, #0x20]
  have hcw70 := codeWord_of_atom_noReloc (Extra := Extra) hspec.real (off := 0x70) (w := 0xa94257f6#32)
    (by decide) (by rw [hspec.bytes]; decide +kernel)
    (producer_reloc_none hspec.relocs (by decide)) (by rw [hspec.bytes]; decide +kernel)
  rw [hspec.addr] at hcw70
  mt_apply (wpStop_ldp64_offset (pc := prodPc + 0x70#64) (ea := sp1 + 0x20#64) (off := 0x20#64)
    (word := 0xa94257f6#32) (v1 := s22) (v2 := s21) (dq := .own 1) (rn := .sp) (rt1 := .x22) (rt2 := .x21) (rb := rb2)
    (by decide) (by decide) (fun _ => by simpa [rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr, hsp, sp1] using hsp1_16)
    (by simp [rb2, rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.writeGpr, hsp, sp1]))
  mt_splitl []; · mt_apply hcw70; mt_exact hProd
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hS20]; · mt_exact hS20
  mt_splitl [hS28]; · rw [show sp1 + 0x20#64 + 8#64 = sp1 + 0x28#64 by bv_omega]; mt_exact hS28
  mt_intro hR hS20 hS28
  rw [show prodPc + 0x70#64 + 4#64 = prodPc + 0x74#64 by bv_omega]
  let rb3 := (rb2.writeReg64 .x22 s22).writeReg64 .x21 s21
  -- +0x74: ldp x24, x23, [sp, #0x10]
  have hcw74 := codeWord_of_atom_noReloc (Extra := Extra) hspec.real (off := 0x74) (w := 0xa9415ff8#32)
    (by decide) (by rw [hspec.bytes]; decide +kernel)
    (producer_reloc_none hspec.relocs (by decide)) (by rw [hspec.bytes]; decide +kernel)
  rw [hspec.addr] at hcw74
  mt_apply (wpStop_ldp64_offset (pc := prodPc + 0x74#64) (ea := sp1 + 0x10#64) (off := 0x10#64)
    (word := 0xa9415ff8#32) (v1 := s24) (v2 := s23) (dq := .own 1) (rn := .sp) (rt1 := .x24) (rt2 := .x23) (rb := rb3)
    (by decide) (by decide) (fun _ => by simpa [rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr, hsp, sp1] using hsp1_16)
    (by simp [rb3, rb2, rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.writeGpr, hsp, sp1]))
  mt_splitl []; · mt_apply hcw74; mt_exact hProd
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hS10]; · mt_exact hS10
  mt_splitl [hS18]; · rw [show sp1 + 0x10#64 + 8#64 = sp1 + 0x18#64 by bv_omega]; mt_exact hS18
  mt_intro hR _ _
  rw [show prodPc + 0x74#64 + 4#64 = prodPc + 0x78#64 by bv_omega]
  let rb4 := (rb3.writeReg64 .x24 s24).writeReg64 .x23 s23
  -- +0x78: ldr x30, [sp], #0x40
  have hcw78 := codeWord_of_atom_noReloc (Extra := Extra) hspec.real (off := 0x78) (w := 0xf84407fe#32)
    (by decide) (by rw [hspec.bytes]; decide +kernel)
    (producer_reloc_none hspec.relocs (by decide)) (by rw [hspec.bytes]; decide +kernel)
  rw [hspec.addr] at hcw78
  mt_apply (wpStop_ldr64_postIdx (pc := prodPc + 0x78#64) (ea := sp1) (off := 0x40#64)
    (word := 0xf84407fe#32) (v := retAddr) (dq := .own 1) (rn := .sp) (rt := .x30) (rb := rb4)
    (by decide) (by decide) (fun _ => by simpa [rb4, rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr, hsp, sp1] using hsp1_16)
    (by simp [rb4, rb3, rb2, rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.writeGpr, hsp, sp1]))
  mt_splitl []; · mt_apply hcw78; mt_exact hProd
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hS0]; · mt_exact hS0
  mt_intro hR _
  rw [show prodPc + 0x78#64 + 4#64 = prodPc + 0x7c#64 by bv_omega]
  let rb5 := (rb4.writeReg64 .sp (sp1 + 0x40#64)).writeReg64 .x30 retAddr
  -- +0x7c: b mt_chan_close (tail call)
  have hjmp7c := wpStop_atom_jump26 (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (tid := tid) (E := ⊤) (off := 0x7c) (sym := "mt_chan_close") (rb := rb5)
    hspec.real hprod_align (producer_jmp7c_rel hspec.relocs) (producer_jmp7c_np hspec.relocs)
    (by rw [hspec.bytes]; decide +kernel) hspec.closeDef hspec.closeVen
  dsimp only at hjmp7c
  rw [hspec.addr, hspec.closeSym] at hjmp7c
  mt_apply hjmp7c; mt_splitl []; · mt_exact hProd
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR
  have hsp5 : rb5.sp = sp0 := by simp only [rb5, MachineRegs.writeReg64, MachineRegs.writeGpr, sp1]; bv_omega
  have hsp5_sub32 : rb5.sp - 32#64 = sp1 + 0x20#64 := by rw [hsp5]; dsimp only [sp1]; bv_omega
  mt_apply (entails_cut (ptsToBytes_join4_32 (Extra := Extra) (addr := sp1 + 0x20#64) (v0 := s22) (v1 := s21) (v2 := s20) (v3 := s19)))
  mt_splitl [hS20, hS28, hS30, hS38]
  · rw [show sp1 + 0x20#64 + 8#64 = sp1 + 0x28#64 by bv_omega,
        show sp1 + 0x20#64 + 16#64 = sp1 + 0x30#64 by bv_omega,
        show sp1 + 0x20#64 + 24#64 = sp1 + 0x38#64 by bv_omega,
        show sp1 + 0x30#64 + 8#64 = sp1 + 0x38#64 by bv_omega]
    mt_frame
  mt_intro hStk32; mt_cases hStk32 as ⟨%stk32, ⟨%hstk32_len, hStk32⟩⟩
  rw [← hsp5_sub32]
  mt_apply (rt.chan_close_spec (stop := stop) (tid := tid)
    (N_mu := nMu) (N_seq := nSeq) (E := ⊤)
    (pc := chanClosePc) (ch := gChAddr) (buf := gChBufAddr) (cap := 4)
    (UserGhost := pipeUserGhost (Extra := Extra) γs γr gDataAddr len)
    (P_in := ghostHalf (Extra := Extra) γs (len, false)) (P_out := iprop(emp))
    (F := iprop(∀ rb' : MachineRegs, (regsOwnAt tid rb' ∗ erasedTrace) -∗ wpStop Program.pureMem stop tid ⊤ retAddr))
    (stkBs := stk32) (rb := rb5) (r := r)
    rfl nMu_sub_top nSeq_sub_top (by rw [hsp5]; exact hsp0_16)
    (by simp [rb5, rb4, rb3, rb2, MachineRegs.writeReg64, MachineRegs.writeGpr])
    hstk32_len (fun q closed => pipe_close_shift q closed))
  mt_splitl []; · mt_exact hRt
  mt_splitl []; · mt_exact hChan
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hStk32]; · mt_exact hStk32
  mt_splitl [hGs]; · mt_exact hGs
  mt_splitl [hRet]; · mt_exact hRet
  mt_intro %rb' %hpcr_ %stk' %hstk_ hR' _ _ _ hRet'
  have hx30_5 : rb5.x30 = retAddr := by simp [rb5, MachineRegs.writeReg64, MachineRegs.writeGpr]
  rw [hx30_5]; mt_specialize hRet' with %rb'; mt_apply hRet'; mt_frame

private theorem producer_fn_loop
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {γs γr : Iris.GName} {len : Nat}
    {sp0 retAddr s20 s19 s22 s21 s24 s23 : BitVec 64}
    {atom : CodeAtom} {gChId : AtomId} {pl : LinkPlacement} {prodSlice : List (BitVec 8)}
    (hspec : ProducerAtomSpec atom gChId pl prodSlice)
    (hsp0_16 : sp0.toNat % 16 = 0) (hlen_le : len ≤ 65536) :
    ∀ (fuel i : Nat) (rb : MachineRegs) (r : ExclRes) (stk64 : List (BitVec 8)),
      len - i ≤ fuel → i < len → stk64.length = 64 →
      rb.sp = sp0 - 64#64 → rb.x19 = gDataAddr + BitVec.ofNat 64 i →
      rb.x20 = gChAddr → rb.x21 = BitVec.ofNat 64 len →
      rb.x22 = -(BitVec.ofNat 64 i) → rb.x23 = BitVec.ofNat 64 i →
      rb.x24 = BitVec.ofNat 64 (i + 256) →
      iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt prodPc prodSlice)) ∗
            rt.RuntimeCode ∗
            rt.Chan nMu nSeq gChAddr gChBufAddr 4 (pipeUserGhost (Extra := Extra) γs γr gDataAddr len) ∗
            erasedTrace ∗
            regsOwnAt tid rb ∗ exclMonAt tid r ∗
            ptsToBytes (sp0 - 64#64 - 64#64) (.own 1) stk64 ∗
            ptsTo64 (sp0 - 64#64) (.own 1) retAddr ∗
            ptsTo64 (sp0 - 64#64 + 0x10#64) (.own 1) s24 ∗ ptsTo64 (sp0 - 64#64 + 0x18#64) (.own 1) s23 ∗
            ptsTo64 (sp0 - 64#64 + 0x20#64) (.own 1) s22 ∗ ptsTo64 (sp0 - 64#64 + 0x28#64) (.own 1) s21 ∗
            ptsTo64 (sp0 - 64#64 + 0x30#64) (.own 1) s20 ∗ ptsTo64 (sp0 - 64#64 + 0x38#64) (.own 1) s19 ∗
            ghostHalf (Extra := Extra) γs (i, false) ∗
            (∀ rb' : MachineRegs, (regsOwnAt tid rb' ∗ erasedTrace) -∗ wpStop Program.pureMem stop tid ⊤ retAddr)) ⊢
        wpStop Program.pureMem stop tid ⊤ (prodPc + 0x30#64) := by
  intro fuel
  induction fuel with
  | zero => intro i _ _ _ hfuel hilt; omega
  | succ fuel ih =>
    intro i rb r stk64 hfuel hilt hstk64 hsp hx19 hx20 hx21 hx22 hx23 hx24
    let sp1 := sp0 - 64#64
    have hsp1_16 : sp1.toNat % 16 = 0 := mod16_sub hsp0_16 (by decide)
    have hprod_align : (pl.atomAddr atom.id).toNat % 4 = 0 := by rw [hspec.addr]; decide
    mt_start as ⟨#hProd, ⟨#hRt, ⟨#hChan, ⟨#hEr,
      ⟨hR, ⟨hEx, ⟨hStk64, ⟨hS0, ⟨hS10, ⟨hS18, ⟨hS20, ⟨hS28, ⟨hS30, ⟨hS38, ⟨hGs, hRet⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    -- +0x30: cmp x21, x24
    let ps1 := AtomSep.subPState (BitVec.ofNat 64 len) (BitVec.ofNat 64 (i + 256))
    let rb1 : MachineRegs := { rb with pstate := ps1 }
    have hev30 : evalPureWord? (prodPc + 0x30#64) 0xeb1802bf#32 rb = some (prodPc + 0x34#64, rb1) := by
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0xeb1802bf#32 = some (.addSubShift .W64 .SUBS .xzr .x21 .x24 .LSL 0) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubNoCarry,
        AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
        MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.setPState, hx21, hx24, ps1, rb1,
        show prodPc + 0x30#64 + 4#64 = prodPc + 0x34#64 by bv_omega]
    prod_pure hProd hR hspec hprod_align 0x30 0xeb1802bf#32 hev30
    -- +0x34: mov x0, x20
    let rb2 : MachineRegs := { rb1 with x0 := gChAddr }
    have hev34 : evalPureWord? (prodPc + 0x34#64) 0xaa1403e0#32 rb1 = some (prodPc + 0x38#64, rb2) := by
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0xaa1403e0#32 = some (.logicalShift .W64 .ORR .x0 .xzr .x20 .LSL 0) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
        AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
        MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb1, rb2, hx20,
        show prodPc + 0x34#64 + 4#64 = prodPc + 0x38#64 by bv_omega]
    prod_pure hProd hR hspec hprod_align 0x34 0xaa1403e0#32 hev34
    -- +0x38: mov x1, x19
    let rb3 : MachineRegs := { rb2 with x1 := gDataAddr + BitVec.ofNat 64 i }
    have hev38 : evalPureWord? (prodPc + 0x38#64) 0xaa1303e1#32 rb2 = some (prodPc + 0x3c#64, rb3) := by
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0xaa1303e1#32 = some (.logicalShift .W64 .ORR .x1 .xzr .x19 .LSL 0) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
        AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
        MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb2, rb1, rb3, hx19,
        show prodPc + 0x38#64 + 4#64 = prodPc + 0x3c#64 by bv_omega]
    prod_pure hProd hR hspec hprod_align 0x38 0xaa1303e1#32 hev38
    -- +0x3c: csel x8, x21, x24, lo
    let endOff : Nat := min len (i + 256)
    have hcsel_eq : (if ConditionHolds .CC ps1 then BitVec.ofNat 64 len else BitVec.ofNat 64 (i + 256)) =
        BitVec.ofNat 64 endOff := by
      dsimp only [ps1, endOff]; rw [AtomSep.conditionHolds_CC_subPState]
      have hlt_iff : ((BitVec.ofNat 64 len) < (BitVec.ofNat 64 (i + 256))) ↔ (len < i + 256) := by
        simp only [BitVec.lt_def, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      by_cases h : len < i + 256
      · simp [hlt_iff.mpr h, Nat.min_eq_left (Nat.le_of_lt h)]
      · simp [mt hlt_iff.mp h, Nat.min_eq_right (Nat.le_of_not_lt h)]
    let rb4 : MachineRegs := { rb3 with x8 := BitVec.ofNat 64 endOff }
    have hev3c : evalPureWord? (prodPc + 0x3c#64) 0x9a9832a8#32 rb3 = some (prodPc + 0x40#64, rb4) := by
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0x9a9832a8#32 = some (.condSelect .W64 .CSEL .x8 .x21 .x24 .CC) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalCondSelectPure, MachineRegs.readReg,
        MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64,
        MachineRegs.writeGpr, rb3, rb2, rb1, rb4, hx21, hx24, hcsel_eq,
        show prodPc + 0x3c#64 + 4#64 = prodPc + 0x40#64 by bv_omega]
    prod_pure hProd hR hspec hprod_align 0x3c 0x9a9832a8#32 hev3c
    -- +0x40: mov x3, xzr
    let rb5 : MachineRegs := { rb4 with x3 := 0#64 }
    have hev40 : evalPureWord? (prodPc + 0x40#64) 0xaa1f03e3#32 rb4 = some (prodPc + 0x44#64, rb5) := by
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0xaa1f03e3#32 = some (.logicalShift .W64 .ORR .x3 .xzr .xzr .LSL 0) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
        AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64, MachineRegs.readReg, MachineRegs.readReg64,
        MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb5,
        show prodPc + 0x40#64 + 4#64 = prodPc + 0x44#64 by bv_omega]
    prod_pure hProd hR hspec hprod_align 0x40 0xaa1f03e3#32 hev40
    -- +0x44: add x23, x23, #0x100
    let rb6 : MachineRegs := { rb5 with x23 := BitVec.ofNat 64 (i + 256) }
    have hev44 : evalPureWord? (prodPc + 0x44#64) 0x910402f7#32 rb5 = some (prodPc + 0x48#64, rb6) := by
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0x910402f7#32 = some (.addSubImm .W64 .ADD .x23 .x23 0x100#12 false) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
        AtomSep.applyOptPState, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
        MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb5, rb4, rb3, rb2, rb1, rb6, hx23,
        show (0x100#12 : BitVec 12).zeroExtend 64 = 256#64 from rfl,
        show BitVec.ofNat 64 i + 256#64 = BitVec.ofNat 64 (i + 256) by bv_omega,
        show prodPc + 0x44#64 + 4#64 = prodPc + 0x48#64 by bv_omega]
    prod_pure hProd hR hspec hprod_align 0x44 0x910402f7#32 hev44
    -- +0x48: add x2, x8, x22
    let clen : Nat := endOff - i
    have hclen_bv : BitVec.ofNat 64 endOff + -(BitVec.ofNat 64 i) = BitVec.ofNat 64 clen := by
      have hi_le : i ≤ endOff := by dsimp only [endOff]; omega
      dsimp only [clen]; bv_omega
    let rb7 : MachineRegs := { rb6 with x2 := BitVec.ofNat 64 clen }
    have hev48 : evalPureWord? (prodPc + 0x48#64) 0x8b160102#32 rb6 = some (prodPc + 0x4c#64, rb7) := by
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0x8b160102#32 = some (.addSubShift .W64 .ADD .x2 .x8 .x22 .LSL 0) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubNoCarry,
        AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
        MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb6, rb5, rb4, rb3, rb2, rb1, rb7,
        hx22, hclen_bv, show prodPc + 0x48#64 + 4#64 = prodPc + 0x4c#64 by bv_omega]
    prod_pure hProd hR hspec hprod_align 0x48 0x8b160102#32 hev48
    -- +0x4c: bl mt_chan_send
    have hcall4c := wpStop_atom_call26 (Extra := Extra) (prog := Program.pureMem) (stop := stop) (tid := tid) (E := ⊤)
      (off := 0x4c) (sym := "mt_chan_send") (rb := rb7)
      hspec.real hprod_align (producer_call4c_rel hspec.relocs) (producer_call4c_np hspec.relocs)
      (by rw [hspec.bytes]; decide +kernel) hspec.sendDef hspec.sendVen
    dsimp only at hcall4c
    rw [hspec.addr, hspec.sendSym] at hcall4c
    mt_apply hcall4c; mt_splitl []; · mt_exact hProd
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    let rbCall : MachineRegs := { rb7 with x30 := prodPc + 0x50#64 }
    have hcall_sp : rbCall.sp = sp1 := by simp [rbCall, rb7, rb6, rb5, rb4, rb3, rb2, rb1, hsp, sp1]
    have hi_clen_le : i + clen ≤ len := by dsimp only [clen, endOff]; omega
    mt_apply (rt.chan_send_spec (stop := stop) (tid := tid)
      (N_mu := nMu) (N_seq := nSeq) (E := ⊤)
      (pc := chanSendPc) (ch := gChAddr) (buf := gChBufAddr) (cap := 4)
      (msg := (gDataAddr + BitVec.ofNat 64 i, BitVec.ofNat 64 clen, 0#64))
      (UserGhost := pipeUserGhost (Extra := Extra) γs γr gDataAddr len)
      (P_in := ghostHalf (Extra := Extra) γs (i, false))
      (P_out := ghostHalf (Extra := Extra) γs (i + clen, false))
      (F := iprop(ptsTo64 sp1 (.own 1) retAddr ∗
                  ptsTo64 (sp1 + 0x10#64) (.own 1) s24 ∗ ptsTo64 (sp1 + 0x18#64) (.own 1) s23 ∗
                  ptsTo64 (sp1 + 0x20#64) (.own 1) s22 ∗ ptsTo64 (sp1 + 0x28#64) (.own 1) s21 ∗
                  ptsTo64 (sp1 + 0x30#64) (.own 1) s20 ∗ ptsTo64 (sp1 + 0x38#64) (.own 1) s19 ∗
                  (∀ rb' : MachineRegs, (regsOwnAt tid rb' ∗ erasedTrace) -∗ wpStop Program.pureMem stop tid ⊤ retAddr)))
      (stkBs := stk64) (rb := rbCall) (r := r)
      rfl nMu_sub_top nSeq_sub_top (by rw [hcall_sp]; exact hsp1_16)
      (by simp [rbCall, rb7, rb6, rb5, rb4, rb3, rb2])
      (by simp [rbCall, rb7, rb6, rb5, rb4, rb3])
      (by simp [rbCall, rb7])
      (by simp [rbCall, rb7, rb6, rb5])
      hstk64 (fun q closed _ => pipe_send_shift hi_clen_le q closed))
    mt_splitl []; · mt_exact hRt
    mt_splitl []; · mt_exact hChan
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hStk64]; · rw [hcall_sp]; mt_exact hStk64
    mt_splitl [hGs]; · mt_exact hGs
    mt_splitl [hS0, hS10, hS18, hS20, hS28, hS30, hS38, hRet]; · mt_frame
    mt_intro %rb8 %hpcr %stk64' %hstk64' hR hEx hStk64 hGs hF
    rw [hcall_sp, show rbCall.x30 = prodPc + 0x50#64 from rfl]
    have h8_sp : rb8.sp = sp1 := by rw [hpcr.sp_eq]; exact hcall_sp
    have h8_x19 : rb8.x19 = gDataAddr + BitVec.ofNat 64 i := by rw [hpcr.x19_eq]; exact hx19
    have h8_x20 : rb8.x20 = gChAddr := by rw [hpcr.x20_eq]; exact hx20
    have h8_x21 : rb8.x21 = BitVec.ofNat 64 len := by rw [hpcr.x21_eq]; exact hx21
    have h8_x22 : rb8.x22 = -(BitVec.ofNat 64 i) := by rw [hpcr.x22_eq]; exact hx22
    have h8_x23 : rb8.x23 = BitVec.ofNat 64 (i + 256) := by rw [hpcr.2.2.2.2.1]
    have h8_x24 : rb8.x24 = BitVec.ofNat 64 (i + 256) := by rw [hpcr.2.2.2.2.2.1]; exact hx24
    -- +0x50: cmp x23, x21
    let ps2 := AtomSep.subPState (BitVec.ofNat 64 (i + 256)) (BitVec.ofNat 64 len)
    let rb9 : MachineRegs := { rb8 with pstate := ps2 }
    have hev50 : evalPureWord? (prodPc + 0x50#64) 0xeb1502ff#32 rb8 = some (prodPc + 0x54#64, rb9) := by
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0xeb1502ff#32 = some (.addSubShift .W64 .SUBS .xzr .x23 .x21 .LSL 0) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubNoCarry,
        AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
        MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.setPState, h8_x23, h8_x21, ps2, rb9,
        show prodPc + 0x50#64 + 4#64 = prodPc + 0x54#64 by bv_omega]
    prod_pure hProd hR hspec hprod_align 0x50 0xeb1502ff#32 hev50
    -- +0x54: add x24, x24, #0x100
    let rb10 : MachineRegs := { rb9 with x24 := BitVec.ofNat 64 (i + 256 + 256) }
    have hev54 : evalPureWord? (prodPc + 0x54#64) 0x91040318#32 rb9 = some (prodPc + 0x58#64, rb10) := by
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0x91040318#32 = some (.addSubImm .W64 .ADD .x24 .x24 0x100#12 false) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
        AtomSep.applyOptPState, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
        MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb9, rb10, h8_x24,
        show (0x100#12 : BitVec 12).zeroExtend 64 = 256#64 from rfl,
        show BitVec.ofNat 64 (i + 256) + 256#64 = BitVec.ofNat 64 (i + 256 + 256) by bv_omega,
        show prodPc + 0x54#64 + 4#64 = prodPc + 0x58#64 by bv_omega]
    prod_pure hProd hR hspec hprod_align 0x54 0x91040318#32 hev54
    -- +0x58: sub x22, x22, #0x100
    let rb11 : MachineRegs := { rb10 with x22 := -(BitVec.ofNat 64 (i + 256)) }
    have hev58 : evalPureWord? (prodPc + 0x58#64) 0xd10402d6#32 rb10 = some (prodPc + 0x5c#64, rb11) := by
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0xd10402d6#32 = some (.addSubImm .W64 .SUB .x22 .x22 0x100#12 false) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
        AtomSep.applyOptPState, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
        MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb10, rb9, rb11, h8_x22,
        show (0x100#12 : BitVec 12).zeroExtend 64 = 256#64 from rfl,
        show -(BitVec.ofNat 64 i) - 256#64 = -(BitVec.ofNat 64 (i + 256)) by bv_omega,
        show prodPc + 0x58#64 + 4#64 = prodPc + 0x5c#64 by bv_omega]
    prod_pure hProd hR hspec hprod_align 0x58 0xd10402d6#32 hev58
    -- +0x5c: add x19, x19, #0x100
    let rb12 : MachineRegs := { rb11 with x19 := gDataAddr + BitVec.ofNat 64 (i + 256) }
    have hev5c : evalPureWord? (prodPc + 0x5c#64) 0x91040273#32 rb11 = some (prodPc + 0x60#64, rb12) := by
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0x91040273#32 = some (.addSubImm .W64 .ADD .x19 .x19 0x100#12 false) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
        AtomSep.applyOptPState, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
        MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb11, rb10, rb9, rb12, h8_x19,
        show (0x100#12 : BitVec 12).zeroExtend 64 = 256#64 from rfl,
        show gDataAddr + BitVec.ofNat 64 i + 256#64 = gDataAddr + BitVec.ofNat 64 (i + 256) by bv_omega,
        show prodPc + 0x5c#64 + 4#64 = prodPc + 0x60#64 by bv_omega]
    prod_pure hProd hR hspec hprod_align 0x5c 0x91040273#32 hev5c
    -- +0x60: b.lo +0x30
    have hcc_iff : ConditionHolds .CC rb12.pstate = decide (i + 256 < len) := by
      change ConditionHolds .CC ps2 = decide (i + 256 < len)
      dsimp only [ps2]; rw [AtomSep.conditionHolds_CC_subPState]
      simp only [BitVec.lt_def, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    by_cases hcont : i + 256 < len
    · rw [show i + clen = i + 256 by dsimp only [clen, endOff]; omega]
      have hev60 : evalPureWord? (prodPc + 0x60#64) 0x54fffe83#32 rb12 = some (prodPc + 0x30#64, rb12) := by
        dsimp only [evalPureWord?]
        rw [show Arm64.decode 0x54fffe83#32 = some (.bCond .CC (-48#64)) by decide]
        dsimp only [isPureRegInstr, AtomSep.evalPureInstr?]
        rw [hcc_iff, decide_eq_true hcont]
        simp only [↓reduceIte, show prodPc + 0x60#64 + (-48#64) = prodPc + 0x30#64 by bv_omega]
      prod_pure hProd hR hspec hprod_align 0x60 0x54fffe83#32 hev60
      mt_cases hF as ⟨hS0, ⟨hS10, ⟨hS18, ⟨hS20, ⟨hS28, ⟨hS30, ⟨hS38, hRet⟩⟩⟩⟩⟩⟩⟩
      mt_apply (ih (i + 256) rb12 none stk64' (by omega) hcont hstk64'
        h8_sp rfl h8_x20 h8_x21 rfl h8_x23 rfl)
      mt_splitl []; · mt_exact hProd
      mt_splitl []; · mt_exact hRt
      mt_splitl []; · mt_exact hChan
      mt_splitl []; · mt_exact hEr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hEx]; · mt_exact hEx
      mt_splitl [hStk64]; · mt_exact hStk64
      mt_splitl [hS0]; · mt_exact hS0
      mt_splitl [hS10]; · mt_exact hS10
      mt_splitl [hS18]; · mt_exact hS18
      mt_splitl [hS20]; · mt_exact hS20
      mt_splitl [hS28]; · mt_exact hS28
      mt_splitl [hS30]; · mt_exact hS30
      mt_splitl [hS38]; · mt_exact hS38
      mt_splitl [hGs]; · mt_exact hGs
      mt_exact hRet
    · rw [show i + clen = len by dsimp only [clen, endOff]; omega]
      have hev60 : evalPureWord? (prodPc + 0x60#64) 0x54fffe83#32 rb12 = some (prodPc + 0x64#64, rb12) := by
        dsimp only [evalPureWord?]
        rw [show Arm64.decode 0x54fffe83#32 = some (.bCond .CC (-48#64)) by decide]
        dsimp only [isPureRegInstr, AtomSep.evalPureInstr?]
        rw [hcc_iff, decide_eq_false hcont]
        simp only [Bool.false_eq_true, ↓reduceIte, show prodPc + 0x60#64 + 4#64 = prodPc + 0x64#64 by bv_omega]
      prod_pure hProd hR hspec hprod_align 0x60 0x54fffe83#32 hev60
      mt_cases hF as ⟨hS0, ⟨hS10, ⟨hS18, ⟨hS20, ⟨hS28, ⟨hS30, ⟨hS38, hRet⟩⟩⟩⟩⟩⟩⟩
      mt_apply (producer_fn_epilogue rt (γs := γs) (γr := γr) (len := len) (sp0 := sp0)
        (retAddr := retAddr) (s20 := s20) (s19 := s19) (s22 := s22) (s21 := s21) (s24 := s24) (s23 := s23)
        (rb := rb12) (r := none) hspec hsp0_16 h8_sp)
      mt_splitl []; · mt_exact hProd
      mt_splitl []; · mt_exact hRt
      mt_splitl []; · mt_exact hChan
      mt_splitl []; · mt_exact hEr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hEx]; · mt_exact hEx
      mt_splitl [hS0]; · mt_exact hS0
      mt_splitl [hS10]; · mt_exact hS10
      mt_splitl [hS18]; · mt_exact hS18
      mt_splitl [hS20]; · mt_exact hS20
      mt_splitl [hS28]; · mt_exact hS28
      mt_splitl [hS30]; · mt_exact hS30
      mt_splitl [hS38]; · mt_exact hS38
      mt_splitl [hGs]; · mt_exact hGs
      mt_exact hRet

/-- Parametric specification for `producer_fn` over any sealed `MiniThreadRTIface` and placement. -/
public theorem producer_fn_spec
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {γs γr : Iris.GName} {len : Nat}
    {rb : MachineRegs} {stkBs : List (BitVec 8)}
    {atom : CodeAtom} {gChId : AtomId} {pl : LinkPlacement} {prodSlice : List (BitVec 8)}
    (hspec : ProducerAtomSpec atom gChId pl prodSlice)
    (hlen_le : len ≤ 65536) (hx0 : rb.x0 = gCtxAddr)
    (hsp : rb.sp = gStackTop) (hstk_len : stkBs.length = 8192) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt prodPc prodSlice)) ∗
          rt.RuntimeCode ∗
          rt.Chan nMu nSeq gChAddr gChBufAddr 4 (pipeUserGhost (Extra := Extra) γs γr gDataAddr len) ∗
          erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid none ∗
          ptsToBytes gStackAddr (.own 1) stkBs ∗
          ptsTo64 gCtxAddr (.own 1) gDataAddr ∗
          ptsTo64 (gCtxAddr + 8#64) (.own 1) (BitVec.ofNat 64 len) ∗
          ghostHalf (Extra := Extra) γs (0, false) ∗
          (∀ rb' : MachineRegs, (regsOwnAt tid rb' ∗ erasedTrace) -∗ wpStop Program.pureMem stop tid ⊤ rb.x30)) ⊢
      wpStop Program.pureMem stop tid ⊤ prodPc := by
  let sp1 : BitVec 64 := gStackTop - 64#64
  have hsp0_16 : gStackTop.toNat % 16 = 0 := by decide
  have hsp1_16 : sp1.toNat % 16 = 0 := by decide
  have hprod_align : (pl.atomAddr atom.id).toNat % 4 = 0 := by rw [hspec.addr]; decide
  have hstk_split1 := ptsToBytes_split_at (Extra := Extra) gStackAddr (.own 1) stkBs 8064 (by omega) (by omega)
  have hstk_split2 := ptsToBytes_split_at (Extra := Extra) (gStackAddr + 8064#64) (.own 1)
    (stkBs.drop 8064) 64 (by simp [hstk_len]) (by simp [hstk_len])
  rw [hstk_split1, hstk_split2,
      show gStackAddr + 8064#64 = sp1 - 64#64 by decide,
      show (sp1 - 64#64) + 64#64 = sp1 by bv_omega]
  mt_start as ⟨#hProd, ⟨#hRt, ⟨#hChan, ⟨#hEr,
    ⟨hR, ⟨hEx, ⟨⟨_, ⟨hStk64, hFrame⟩⟩, ⟨hCtx0, ⟨hCtx1, ⟨hGs, hRet⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut (ptsToBytes_split_frame64 (Extra := Extra) (sp := sp1) (bs := (stkBs.drop 8064).drop 64) (by simp only [List.length_drop, hstk_len])))
  mt_splitl [hFrame]; · mt_exact hFrame
  mt_intro hFr; mt_cases hFr as ⟨%v0, ⟨%v2, ⟨%v3, ⟨%v4, ⟨%v5, ⟨%v6, ⟨%v7,
    ⟨hS0, ⟨hS10, ⟨hS18, ⟨hS20, ⟨hS28, ⟨hS30, hS38⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- +0x00: str x30, [sp, #-0x40]!
  have hcw00 := codeWord_of_atom_noReloc (Extra := Extra) hspec.real (off := 0) (w := 0xf81c0ffe#32)
    (by decide) (by rw [hspec.bytes]; decide +kernel)
    (producer_reloc_none hspec.relocs (by decide)) (by rw [hspec.bytes]; decide +kernel)
  rw [hspec.addr, BitVec.add_zero] at hcw00
  mt_apply (wpStop_str64_preIdx (pc := prodPc) (ea := sp1) (off := -0x40#64)
    (word := 0xf81c0ffe#32) (old := v0) (rn := .sp) (rt := .x30) (rb := rb) (r := none)
    (by decide) (by decide) (fun _ => by rw [hsp]; exact hsp0_16)
    (by simp [MachineRegs.readReg64, hsp, sp1]; bv_omega))
  mt_splitl []; · mt_apply hcw00; mt_exact hProd
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hS0]; · mt_exact hS0
  mt_intro hR hEx hS0
  let rb1 := rb.writeReg64 .sp sp1
  -- +0x04: stp x22, x21, [sp, #0x20]
  have hcw04 := codeWord_of_atom_noReloc (Extra := Extra) hspec.real (off := 4) (w := 0xa90257f6#32)
    (by decide) (by rw [hspec.bytes]; decide +kernel)
    (producer_reloc_none hspec.relocs (by decide)) (by rw [hspec.bytes]; decide +kernel)
  rw [hspec.addr] at hcw04
  mt_apply (wpStop_stp64_offset (pc := prodPc + 4#64) (ea := sp1 + 0x20#64) (off := 0x20#64)
    (word := 0xa90257f6#32) (old1 := v4) (old2 := v5) (rn := .sp) (rt1 := .x22) (rt2 := .x21) (rb := rb1) (r := none)
    (by decide) (by decide) (fun _ => by simpa [rb1, MachineRegs.writeReg64] using hsp1_16)
    (by simp [rb1, MachineRegs.readReg64, MachineRegs.writeReg64]))
  mt_splitl []; · mt_apply hcw04; mt_exact hProd
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hS20]; · mt_exact hS20
  mt_splitl [hS28]; · rw [show sp1 + 0x20#64 + 8#64 = sp1 + 0x28#64 by bv_omega]; mt_exact hS28
  mt_intro hR hEx hS20 hS28
  rw [show prodPc + 4#64 + 4#64 = prodPc + 8#64 by bv_omega]
  -- +0x08: ldr x21, [x0, #0x8]
  have hcw08 := codeWord_of_atom_noReloc (Extra := Extra) hspec.real (off := 8) (w := 0xf9400415#32)
    (by decide) (by rw [hspec.bytes]; decide +kernel)
    (producer_reloc_none hspec.relocs (by decide)) (by rw [hspec.bytes]; decide +kernel)
  rw [hspec.addr] at hcw08
  mt_apply (wpStop_ldr64_offset (pc := prodPc + 8#64) (ea := gCtxAddr + 8#64) (off := 8#64)
    (word := 0xf9400415#32) (v := BitVec.ofNat 64 len) (rn := .x0) (rt := .x21) (dq := .own 1) (rb := rb1)
    (by decide) (by decide) (fun h => by cases h)
    (by simp [rb1, MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg64, hx0]))
  mt_splitl []; · mt_apply hcw08; mt_exact hProd
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hCtx1]; · mt_exact hCtx1
  mt_intro hR _
  rw [show prodPc + 8#64 + 4#64 = prodPc + 0x0c#64 by bv_omega]
  let rb2 := rb1.writeReg64 .x21 (BitVec.ofNat 64 len)
  -- +0x0c: stp x24, x23, [sp, #0x10]
  have hcw0c := codeWord_of_atom_noReloc (Extra := Extra) hspec.real (off := 0x0c) (w := 0xa9015ff8#32)
    (by decide) (by rw [hspec.bytes]; decide +kernel)
    (producer_reloc_none hspec.relocs (by decide)) (by rw [hspec.bytes]; decide +kernel)
  rw [hspec.addr] at hcw0c
  mt_apply (wpStop_stp64_offset (pc := prodPc + 0x0c#64) (ea := sp1 + 0x10#64) (off := 0x10#64)
    (word := 0xa9015ff8#32) (old1 := v2) (old2 := v3) (rn := .sp) (rt1 := .x24) (rt2 := .x23) (rb := rb2) (r := none)
    (by decide) (by decide) (fun _ => by simpa [rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr] using hsp1_16)
    (by simp [rb2, rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.writeGpr]))
  mt_splitl []; · mt_apply hcw0c; mt_exact hProd
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hS10]; · mt_exact hS10
  mt_splitl [hS18]; · rw [show sp1 + 0x10#64 + 8#64 = sp1 + 0x18#64 by bv_omega]; mt_exact hS18
  mt_intro hR hEx hS10 hS18
  rw [show prodPc + 0x0c#64 + 4#64 = prodPc + 0x10#64 by bv_omega]
  -- +0x10: stp x20, x19, [sp, #0x30]
  have hcw10 := codeWord_of_atom_noReloc (Extra := Extra) hspec.real (off := 0x10) (w := 0xa9034ff4#32)
    (by decide) (by rw [hspec.bytes]; decide +kernel)
    (producer_reloc_none hspec.relocs (by decide)) (by rw [hspec.bytes]; decide +kernel)
  rw [hspec.addr] at hcw10
  mt_apply (wpStop_stp64_offset (pc := prodPc + 0x10#64) (ea := sp1 + 0x30#64) (off := 0x30#64)
    (word := 0xa9034ff4#32) (old1 := v6) (old2 := v7) (rn := .sp) (rt1 := .x20) (rt2 := .x19) (rb := rb2) (r := none)
    (by decide) (by decide) (fun _ => by simpa [rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr] using hsp1_16)
    (by simp [rb2, rb1, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.writeGpr]))
  mt_splitl []; · mt_apply hcw10; mt_exact hProd
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hS30]; · mt_exact hS30
  mt_splitl [hS38]; · rw [show sp1 + 0x30#64 + 8#64 = sp1 + 0x38#64 by bv_omega]; mt_exact hS38
  mt_intro hR hEx hS30 hS38
  rw [show prodPc + 0x10#64 + 4#64 = prodPc + 0x14#64 by bv_omega]
  -- +0x14: cbz x21, +0x64
  by_cases hlen0 : len = 0
  · subst hlen0
    have hev14 : evalPureWord? (prodPc + 0x14#64) 0xb4000295#32 rb2 = some (prodPc + 0x64#64, rb2) := by
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0xb4000295#32 = some (.cbz .W64 false .x21 0x50#64) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
        rb2, MachineRegs.writeReg64, MachineRegs.writeGpr,
        show prodPc + 0x14#64 + 0x50#64 = prodPc + 0x64#64 by bv_omega]
    prod_pure hProd hR hspec hprod_align 0x14 0xb4000295#32 hev14
    rw [show sp1 + 0x10#64 + 8#64 = sp1 + 0x18#64 by bv_omega,
        show sp1 + 0x20#64 + 8#64 = sp1 + 0x28#64 by bv_omega,
        show sp1 + 0x30#64 + 8#64 = sp1 + 0x38#64 by bv_omega]
    mt_apply (producer_fn_epilogue rt (γs := γs) (γr := γr) (len := 0) (sp0 := gStackTop)
      (retAddr := rb.readReg64 .x30) (s20 := rb2.readReg64 .x20) (s19 := rb2.readReg64 .x19)
      (s22 := rb1.readReg64 .x22) (s21 := rb1.readReg64 .x21)
      (s24 := rb2.readReg64 .x24) (s23 := rb2.readReg64 .x23)
      (rb := rb2) (r := none) hspec hsp0_16
      (by simp [rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr, sp1]))
    mt_frame
  · have hlen_pos : 0 < len := Nat.pos_of_ne_zero hlen0
    have hne0 : BitVec.ofNat 64 len ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)] at this; omega
    have hev14 : evalPureWord? (prodPc + 0x14#64) 0xb4000295#32 rb2 = some (prodPc + 0x18#64, rb2) := by
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0xb4000295#32 = some (.cbz .W64 false .x21 0x50#64) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
        rb2, MachineRegs.writeReg64, MachineRegs.writeGpr, beq_false_of_ne hne0,
        show prodPc + 0x14#64 + 4#64 = prodPc + 0x18#64 by bv_omega]
    prod_pure hProd hR hspec hprod_align 0x14 0xb4000295#32 hev14
    -- +0x18: ldr x19, [x0]
    have hcw18 := codeWord_of_atom_noReloc (Extra := Extra) hspec.real (off := 0x18) (w := 0xf9400013#32)
      (by decide) (by rw [hspec.bytes]; decide +kernel)
      (producer_reloc_none hspec.relocs (by decide)) (by rw [hspec.bytes]; decide +kernel)
    rw [hspec.addr] at hcw18
    mt_apply (wpStop_ldr64_offset (pc := prodPc + 0x18#64) (ea := gCtxAddr) (off := 0#64)
      (word := 0xf9400013#32) (v := gDataAddr) (rn := .x0) (rt := .x19) (dq := .own 1) (rb := rb2)
      (by decide) (by decide) (fun h => by cases h)
      (by simp [rb2, rb1, MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg64, MachineRegs.writeGpr, hx0]))
    mt_splitl []; · mt_apply hcw18; mt_exact hProd
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hCtx0]; · mt_exact hCtx0
    mt_intro hR _
    rw [show prodPc + 0x18#64 + 4#64 = prodPc + 0x1c#64 by bv_omega]
    let rb3 := rb2.writeReg64 .x19 gDataAddr
    -- +0x1c: mov x22, xzr
    let rb4 : MachineRegs := { rb3 with x22 := 0#64 }
    have hev1c : evalPureWord? (prodPc + 0x1c#64) 0xaa1f03f6#32 rb3 = some (prodPc + 0x20#64, rb4) := by
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0xaa1f03f6#32 = some (.logicalShift .W64 .ORR .x22 .xzr .xzr .LSL 0) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
        AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64, MachineRegs.readReg, MachineRegs.readReg64,
        MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb4,
        show prodPc + 0x1c#64 + 4#64 = prodPc + 0x20#64 by bv_omega]
    prod_pure hProd hR hspec hprod_align 0x1c 0xaa1f03f6#32 hev1c
    -- +0x20: mov x23, xzr
    let rb5 : MachineRegs := { rb4 with x23 := 0#64 }
    have hev20 : evalPureWord? (prodPc + 0x20#64) 0xaa1f03f7#32 rb4 = some (prodPc + 0x24#64, rb5) := by
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0xaa1f03f7#32 = some (.logicalShift .W64 .ORR .x23 .xzr .xzr .LSL 0) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
        AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64, MachineRegs.readReg, MachineRegs.readReg64,
        MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb5,
        show prodPc + 0x20#64 + 4#64 = prodPc + 0x24#64 by bv_omega]
    prod_pure hProd hR hspec hprod_align 0x20 0xaa1f03f7#32 hev20
    -- +0x24: mov w24, #0x100
    let rb6 : MachineRegs := { rb5 with x24 := 256#64 }
    have hev24 : evalPureWord? (prodPc + 0x24#64) 0x52802018#32 rb5 = some (prodPc + 0x28#64, rb6) := by
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0x52802018#32 = some (.moveWide .W32 .MOVZ .x24 0x100#16 0) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure, MachineRegs.writeReg,
        MachineRegs.writeReg64, MachineRegs.writeGpr, rb6, show prodPc + 0x24#64 + 4#64 = prodPc + 0x28#64 by bv_omega]
    prod_pure hProd hR hspec hprod_align 0x24 0x52802018#32 hev24
    -- +0x28..+0x2c: adrp/add x20, g_ch
    have hadrp28 := wpStop_atom_adrpAdd (Extra := Extra) (prog := Program.pureMem) (stop := stop) (tid := tid) (E := ⊤)
      (off := 0x28) (rdBits := 20#32)
      (r1 := { offset := 0x28, kind := .adrpHi21, target := .atom gChId 0, addend := 0 })
      (rd := .x20) (rb := rb6) hspec.real hprod_align
      (producer_adrp28 hspec.bytes hspec.relocs)
      (by rw [hspec.bytes]; decide +kernel) (by rw [hspec.bytes]; decide +kernel)
      (by rw [hspec.bytes]; decide +kernel) (by rw [hspec.bytes]; decide +kernel)
      (by rw [hspec.bytes]; decide +kernel) (by decide +kernel) (by decide) (by decide)
    dsimp only at hadrp28
    rw [hspec.addr, hspec.gCh] at hadrp28
    mt_apply hadrp28; mt_splitl []; · mt_exact hProd
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    let rb7 := rb6.writeReg64 .x20 gChAddr
    rw [show sp1 + 0x10#64 + 8#64 = sp1 + 0x18#64 by bv_omega,
        show sp1 + 0x20#64 + 8#64 = sp1 + 0x28#64 by bv_omega,
        show sp1 + 0x30#64 + 8#64 = sp1 + 0x38#64 by bv_omega]
    mt_apply (producer_fn_loop rt (γs := γs) (γr := γr) (len := len) (sp0 := gStackTop)
      (retAddr := rb.readReg64 .x30) (s20 := rb2.readReg64 .x20) (s19 := rb2.readReg64 .x19)
      (s22 := rb1.readReg64 .x22) (s21 := rb1.readReg64 .x21)
      (s24 := rb2.readReg64 .x24) (s23 := rb2.readReg64 .x23)
      hspec hsp0_16 hlen_le len 0 rb7 none ((stkBs.drop 8064).take 64)
      (by omega) hlen_pos (by simp only [List.length_take, List.length_drop, hstk_len]; omega)
      rfl
      (by change gDataAddr = _; simp)
      rfl
      rfl
      (by change (0#64 : BitVec 64) = _; simp)
      rfl
      rfl)
    mt_frame

end ParametricProducer

end CaseStudies.MiniThreadRT.Proofs.Programs.GoroutinePipe
