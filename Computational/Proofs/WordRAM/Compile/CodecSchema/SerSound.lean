/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodecSchema.Leaves  -- proof-setup: allow-public-import TouchedBelow, BlockExitsTouched, DetBT appear in public signatures
import Computational.Proofs.WordRAM.Compile.MacroWord.LoopV
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.MacroWord.SerComb
import Computational.Proofs.WordRAM.Compile.MacroWord.SerList
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Native.BitsRdBase
import Computational.Proofs.WordRAM.Native.BitsWr
import Computational.Proofs.WordRAM.Native.BitsWrAux

/-!
# Unified Serializer Soundness Engine for `CodecSchema` (`CodecSchema/SerSound`)

**Not trusted.** Strictly layered above `CodecSchema/{Schema,Leaves}`, `RamLib/`, `Native/*`, and
`Compile/MacroWord/` — zero upward imports of `Templates/*`, `Touched/*`, `Session/*`, or
`Form1/*`.

Discharges EVERY serializer verification obligation across all 11 `WireSchema` constructors
(including arbitrary nested `.list`, `.fixed`, and `.tagged`) via ONE structural induction
(`compileSerCode_detBT` / `compileSer_sound`):
* `SerFSOKT` (stack-buffered schemas with `s.serStk` scratch words),
* `SerFOKT` & `NSerIT` (zero-stack list-free schemas),
* `SmallP N`, `QFree`, `BlockExitsTouched`, linear `serTD`, and exact `s.encode`/`s.decode` linkage.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CodecSchema.SerSound

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond
  Fits wordsFor wordBits packBits writeWords)
open _root_.ReductionDsl (Sig Ty)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_data condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt cellPtr)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regOut regLen regSt SerPre SerPost
  SerOK SerHaltPost)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_pc AgreeOn
  Repr_stable)
open Computational.Proofs.WordRAM.Compile.Codec (SerFPre SerFPost SerFOK)
open Computational.Proofs.WordRAM.Compile.QueryG (writeWords_below unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB QFree noQ_of_block DetB.queries)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB rD
  fits_mono set_regs navFrom NavIn navFrom_append navIn_append nav_stable navCode navCode_data
  navCode_safe)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC iteC_parts)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerList (cellPtr_succ)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_spec)
open Computational.Proofs.WordRAM.Native.Layout (Frame encList fixBits fixBits_length)
open Computational.Proofs.WordRAM.Native.Code (loopC putBit_length wrConst wrConst_length wrBlob
  wrBlob_length loopC_length)
open Computational.Proofs.WordRAM.Native.LeafSpec (WrPre WrPost)
open Computational.Proofs.WordRAM.Native.BitsRdBase (wordsFor_mono)
open Computational.Proofs.WordRAM.Native.BitsWrAux (wordsAt_writeWords)
open Computational.Proofs.WordRAM.Native.BitsWr (lenR_ne loopC_parts fits_one packBits_length_mono
  WrInv wrInv_init wrPost_of_inv)
open Computational.Proofs.WordRAM.Native.DesI (nscr_ne)
open Computational.Proofs.WordRAM.Native.DesCost (wordsFor_le_self)
open Computational.Proofs.WordRAM.Native.SerI (wrConstSeq wrConstSeq_length wrPre_mono wrPre_goto
  wrPre_after_post wrPost_nil NSerPre NSerI nwSerPre nwSerPost nwSerPre_length nwSerPre_safe
  nwSerPre_facts nwSerPost_safe nwSerPost_facts SerKeepN)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow BlockTouched
  BlockExitsTouched InstrTouchedBelow InstrsTouchedBelow)
open Computational.Proofs.WordRAM.Compile.CodecSchema.Schema (BaseCodec WireSchema TagSchema
  serListPre serListB1 serListB2 serListPostR phaseSerPrologue phaseSerPrologue_length
  compileSerCode compileTagSerCode compileSerBlock compileSerPhaseCode compileSerCode_length
  compileTagSerCode_length compileSerBlock_length compileSerPhaseCode_length qfree_compileSerCode
  qfree_compileSerBlock qfree_compileSerPhaseCode sp_compileSerBlock sp_compileSerPhaseCode)
open Computational.Proofs.WordRAM.Compile.CodecSchema.Leaves (DetBT DetBT.toDetB
  DetBT.toBlockExitsTouched DetBT.toBlockTouched DetBT.mono DetBT.len_eq detBT_vac detBT_point
  detBT_param detBT_straight detBT_seq detBT_ite_true detBT_ite_false detBT_loopK blockAt_cons
  allNoMem instrsTouchedBelow_of_noMem navCode_touched wrBit_detBT wrConst_detBT wrConstSeq_detBT
  wrFix_detBT wrNat_detBT wrBlob_detBT)

/-! ## §1. Unified Serializer Soundness (ALL 11 Constructors, Stack-Buffered & Zero-Stack) -/

section SerSound

variable {S : Sig}

/-- Stack-buffered stream-writer postcondition: identical to `WrPost`, allowing scratch writes in
the `stk`-word window `[rC - stk, rC)` while preserving all memory `< rC - stk` and matching
`writeWords` at all addresses `≥ rC`. At `stk = 0`, equivalent to `WrPost`. -/
@[expose] def WrPostS (w : Nat) (lenR : Fin numRegs) (stk : Nat) (acc new : List Bool)
    (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs lenR = (acc ++ new).length ∧
  (∀ a, a < c.data.regs rC - stk → c'.data.mem a = c.data.mem a) ∧
  (∀ a, c.data.regs rC ≤ a →
    c'.data.mem a = writeWords c.data.mem (c.data.regs rC) (packBits w (acc ++ new)) a) ∧
  (∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ lenR →
    c'.data.regs i = c.data.regs i)

/-- Stack-buffered entry precondition of a schema serializer node at path `π` from root `R` in heap
window `[hb, H)`, with `stk`-word scratch buffer `[H, rC)` below the output stream at `rC`. -/
structure NSerPreS (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (lenR : Fin numRegs) (stk hb H R : Nat) (t : Ty S) (v : t.denote) (π : List Bool)
    (acc : List Bool) (m : Nat) (c : RAMCfg numRegs) : Prop where
  wrPre : WrPre w lenR acc m c
  root : c.data.regs rR = R
  hpLeC : H + stk ≤ c.data.regs rC
  navIn : NavIn c.data.mem H R π
  repr : Repr w enc hb H c.data.mem t v (navFrom c.data.mem R π)

section SerSHelpers

variable {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}

theorem wrPost_toWrPostS {acc new : List Bool} {c c' : RAMCfg numRegs} (stk : Nat)
    (h : WrPost w lenR acc new c c') : WrPostS w lenR stk acc new c c' :=
  ⟨h.1, fun a ha => by rw [h.2.1]; exact writeWords_below _ _ _ (by omega),
   fun a _ => by rw [h.2.1], h.2.2⟩

theorem WrPostS.mono_stk {stk stk' : Nat} {acc new : List Bool} {c c' : RAMCfg numRegs}
    (hle : stk ≤ stk') (h : WrPostS w lenR stk acc new c c') :
    WrPostS w lenR stk' acc new c c' :=
  ⟨h.1, fun a ha => h.2.1 a (by omega), h.2.2.1, h.2.2.2⟩

theorem WrPostS.toWrPost_zero {acc new : List Bool} {c c' : RAMCfg numRegs}
    (h : WrPostS w lenR 0 acc new c c') : WrPost w lenR acc new c c' := by
  refine ⟨h.1, funext fun a => ?_, h.2.2.2⟩
  by_cases ha : a < c.data.regs rC
  · rw [h.2.1 a (by omega), writeWords_below _ _ _ ha]
  · exact h.2.2.1 a (by omega)

theorem wrPostS_data {stk : Nat} {acc new : List Bool} {c d c' d' : RAMCfg numRegs}
    (hc : c.data = d.data) (hc' : c'.data = d'.data)
    (h : WrPostS w lenR stk acc new d d') : WrPostS w lenR stk acc new c c' := by
  simp only [WrPostS, hc, hc']; exact h

theorem wrPostS_after_nav {stk : Nat} {π acc new : List Bool} {c c' : RAMCfg numRegs}
    (h1 : c.data.regs rONE = 1) (hp : WrPostS w lenR stk acc new (execs (navCode π) c) c') :
    WrPostS w lenR stk acc new c c' := by
  have hd := navCode_data π c h1
  obtain ⟨hl, hlo, hhi, hr⟩ := hp
  refine ⟨hl, fun a ha => by simpa [hd] using hlo a (by simpa [hd] using ha),
    fun a ha => by simpa [hd] using hhi a (by simpa [hd] using ha),
    fun i i1 i2 i3 i4 i5 i6 i7 => by rw [hr i i1 i2 i3 i4 i5 i6 i7]; simp [hd, i1]⟩

theorem wrPre_after_postS (h13 : 13 ≤ lenR.val) {stk : Nat} {acc bs₁ : List Bool} {m₂ : Nat}
    {c c₁ : RAMCfg numRegs} (hpre : WrPre w lenR acc (bs₁.length + m₂) c)
    (hp₁ : WrPostS w lenR stk acc bs₁ c c₁) :
    WrPre w lenR (acc ++ bs₁) m₂ c₁ := by
  obtain ⟨hlen, _, hhi, hregs⟩ := hp₁
  have hr1 := hregs rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lenR_ne h13 (by decide)).symm
  have hrZ := hregs rZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lenR_ne h13 (by decide)).symm
  have hrW := hregs rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lenR_ne h13 (by decide)).symm
  have hrC := hregs rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lenR_ne h13 (by decide)).symm
  refine ⟨hpre.wpos, hr1.trans hpre.one, hrZ.trans hpre.zero, hrW.trans hpre.wr, ?_, hlen, ?_⟩
  · intro k hk
    rw [hrC, hhi (c.data.regs rC + k) (by omega)]
    exact wordsAt_writeWords _ _ _ k hk
  · rw [hrC, List.length_append]
    exact fits_mono hpre.fit (by omega)

theorem wrPostS_trans (h13 : 13 ≤ lenR.val) {stk : Nat} {acc bs₁ bs₂ : List Bool}
    {c c₁ c₂ : RAMCfg numRegs} (hw : 0 < w) (hp₁ : WrPostS w lenR stk acc bs₁ c c₁)
    (hp₂ : WrPostS w lenR stk (acc ++ bs₁) bs₂ c₁ c₂) :
    WrPostS w lenR stk acc (bs₁ ++ bs₂) c c₂ := by
  obtain ⟨_, hlo₁, hhi₁, hr₁⟩ := hp₁
  obtain ⟨hlen₂, hlo₂, hhi₂, hr₂⟩ := hp₂
  have hrC := hr₁ rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lenR_ne h13 (by decide)).symm
  have hplen := packBits_length_mono (w := w) (a := acc ++ bs₁) (b := (acc ++ bs₁) ++ bs₂)
    hw (by simp)
  refine ⟨by rw [hlen₂, List.append_assoc],
    fun a ha => (hlo₂ a (by rw [hrC]; exact ha)).trans (hlo₁ a ha),
    fun a ha => ?_,
    fun i i1 i2 i3 i4 i5 i6 i7 => (hr₂ i i1 i2 i3 i4 i5 i6 i7).trans (hr₁ i i1 i2 i3 i4 i5 i6 i7)⟩
  rw [hhi₂ a (by rw [hrC]; exact ha), hrC, List.append_assoc]
  simp only [writeWords]
  split_ifs with h1
  · rfl
  · rw [hhi₁ a ha]; simp only [writeWords]; split_ifs with h2
    · rw [← List.append_assoc] at h1; omega
    · rfl

theorem NSerPreS.fitsH {stk hb H R : Nat} {t : Ty S} {v : t.denote} {π acc : List Bool} {m : Nat}
    {c : RAMCfg numRegs} (h : NSerPreS w enc lenR stk hb H R t v π acc m c) : Fits w H :=
  fits_mono h.wrPre.fit (have := h.hpLeC; by omega)

theorem NSerPreS.mono {stk hb H R : Nat} {t : Ty S} {v : t.denote} {π acc : List Bool} {m m' : Nat}
    {c : RAMCfg numRegs} (h : NSerPreS w enc lenR stk hb H R t v π acc m c) (hm : m' ≤ m) :
    NSerPreS w enc lenR stk hb H R t v π acc m' c :=
  { h with wrPre := wrPre_mono h.wrPre hm }

theorem NSerPreS.mono_stk {stk stk' hb H R : Nat} {t : Ty S} {v : t.denote} {π acc : List Bool}
    {m : Nat} {c : RAMCfg numRegs} (h : NSerPreS w enc lenR stk hb H R t v π acc m c)
    (hle : stk' ≤ stk) : NSerPreS w enc lenR stk' hb H R t v π acc m c :=
  { h with hpLeC := by have := h.hpLeC; omega }

theorem NSerPreS.goto_pc {stk hb H R : Nat} {t : Ty S} {v : t.denote} {π acc : List Bool} {m : Nat}
    {c : RAMCfg numRegs} (pc : Nat) (h : NSerPreS w enc lenR stk hb H R t v π acc m c) :
    NSerPreS w enc lenR stk hb H R t v π acc m (goto c pc) :=
  ⟨wrPre_goto pc h.wrPre, h.root, h.hpLeC, h.navIn, h.repr⟩

theorem NSerPreS.ofNSerPre {hb H R : Nat} {t : Ty S} {v : t.denote} {π acc : List Bool} {m : Nat}
    {c : RAMCfg numRegs} (h : NSerPre w enc lenR hb H R t v π acc m c) :
    NSerPreS w enc lenR 0 hb H R t v π acc m c :=
  ⟨h.wrPre, h.root, by simpa using h.hpLeC, h.navIn, h.repr⟩

theorem nserPreS_after_postS (h13 : 13 ≤ lenR.val) {stk hb H R : Nat} {t : Ty S} {v : t.denote}
    {π acc bs₁ : List Bool} {m₂ : Nat} {c c₁ : RAMCfg numRegs}
    (hpre : WrPre w lenR acc (bs₁.length + m₂) c) (hR : c.data.regs rR = R)
    (hHC : H + stk ≤ c.data.regs rC) (hnav : NavIn c.data.mem H R π)
    (hrep : Repr w enc hb H c.data.mem t v (navFrom c.data.mem R π))
    (hp₁ : WrPostS w lenR stk acc bs₁ c c₁) :
    NSerPreS w enc lenR stk hb H R t v π (acc ++ bs₁) m₂ c₁ := by
  have hm : ∀ a, a < H → c₁.data.mem a = c.data.mem a :=
    fun a ha => hp₁.2.1 a (by omega)
  obtain ⟨eNav, hnav'⟩ := nav_stable hm R π hnav
  have hag : AgreeOn hb H c.data.mem c₁.data.mem := fun a _ ha => hm a ha
  have hrR := hp₁.2.2.2 rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lenR_ne h13 (by decide)).symm
  have hrC := hp₁.2.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lenR_ne h13 (by decide)).symm
  refine ⟨wrPre_after_postS h13 hpre hp₁, hrR.trans hR, hrC ▸ hHC, hnav', ?_⟩
  rw [eNav]
  exact Repr_stable (w := w) (enc := enc) hag t v _ hrep

theorem nserPreS_after_nav (h13 : 13 ≤ lenR.val) {stk hb H R : Nat} {t : Ty S} {v : t.denote}
    {π acc : List Bool} {m : Nat} {c : RAMCfg numRegs}
    (h : NSerPreS w enc lenR stk hb H R t v π acc m c) :
    NSerPreS w enc lenR stk hb H R t v π acc m (execs (navCode π) c) ∧
      (execs (navCode π) c).data.regs rX = navFrom (execs (navCode π) c).data.mem R π := by
  have hd := navCode_data π c h.wrPre.one
  have hneL : lenR ≠ rX := lenR_ne h13 (by decide)
  refine ⟨⟨⟨h.wrPre.wpos, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [hd, h.wrPre.one]
  · simp [hd, h.wrPre.zero]
  · simp [hd, h.wrPre.wr]
  · simp [hd]; exact h.wrPre.words
  · simp [hd, hneL, h.wrPre.len]
  · simp [hd]; exact h.wrPre.fit
  · simp [hd, h.root]
  · simp [hd]; exact h.hpLeC
  · simp [hd]; exact h.navIn
  · simp [hd]; exact h.repr
  · simp [hd, h.root]

theorem detBT_after_navSerS {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    (h13 : 13 ≤ lenR.val) {stk hb H R : Nat} {t : Ty S} {v : t.denote} {π acc new : List Bool}
    {m o L T : Nat} (hnav : BlockAt p o (navCode π))
    {g : RAMCfg numRegs → RAMCfg numRegs}
    (hrest : DetBT (spec := spec) w M p (o + (navCode π).length) L
      (fun c => NSerPreS w enc lenR stk hb H R t v π acc m c ∧
        c.data.regs rX = navFrom c.data.mem R π) g
      (WrPostS w lenR stk acc new) T
      (fun c => c.data.regs rC + wordsFor w (acc.length + new.length))) :
    DetBT (spec := spec) w M p o ((navCode π).length + L)
      (NSerPreS w enc lenR stk hb H R t v π acc m)
      (fun c => g (execs (navCode π) c))
      (WrPostS w lenR stk acc new) ((navCode π).length + T)
      (fun c => c.data.regs rC + wordsFor w (acc.length + new.length)) := by
  have hA := detBT_straight (spec := spec) (w := w) (M := M) (p := p) (navCode π) o hnav
    (NSerPreS w enc lenR stk hb H R t v π acc m)
    (fun c => c.data.regs rC + wordsFor w (acc.length + new.length))
    (fun c hc => navCode_safe w H hc.fitsH π c hc.wrPre.one (hc.root ▸ hc.navIn))
    (fun c _ hc => navCode_touched π hc.wrPre.one (hc.root ▸ hc.navIn)
      (by have := hc.hpLeC; omega))
  exact (detBT_seq hA hrest (fun _ _ hc _ => nserPreS_after_nav h13 hc)
    (fun _ _ _ => le_rfl)
    (fun c _ hc _ => by simp [navCode_data π c hc.wrPre.one])).mono
    (fun _ h => h) (fun _ _ hc hq => wrPostS_after_nav hc.wrPre.one hq.2)
    (fun _ _ _ => le_rfl) le_rfl

private theorem wrPre_copy_rN_S (h13 : 13 ≤ lenR.val) {k : Nat} {acc : List Bool}
    {c : RAMCfg numRegs} (h : WrPre w lenR acc k c) :
    WrPre w lenR acc k (execs [RAMInstr.copy rN rX] c) :=
  ⟨h.wpos, by simp [exec, h.one], by simp [exec, h.zero], by simp [exec, h.wr],
   by simpa [exec] using h.words, by simp [exec, lenR_ne (i := rN) h13 (by decide), h.len],
   by simpa [exec] using h.fit⟩

private theorem nserS_copyN_detBT {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    (h13 : 13 ≤ lenR.val) {t : Ty S} (π : List Bool)
    {o hb H R lB tB : Nat} {v : t.denote} {acc outB : List Bool}
    {PreB : RAMCfg numRegs → Prop} {gB : RAMCfg numRegs → RAMCfg numRegs}
    (hnav : BlockAt p o (navCode π))
    (hc1 : BlockAt p (o + (navCode π).length) [RAMInstr.copy rN rX])
    (hB : DetBT (spec := spec) w M p (o + (navCode π).length + 1) lB PreB gB
      (WrPost w lenR acc outB) tB
      (fun c => c.data.regs rC + wordsFor w (acc.length + outB.length)))
    (hPreB : ∀ c, NSerPreS w enc lenR 0 hb H R t v π acc outB.length c →
      c.data.regs rX = navFrom c.data.mem R π → PreB (execs [RAMInstr.copy rN rX] c)) :
    ∃ g, DetBT (spec := spec) w M p o ((navCode π).length + (1 + lB))
      (NSerPreS w enc lenR 0 hb H R t v π acc outB.length) g
      (WrPostS w lenR 0 acc outB) ((navCode π).length + 1 + tB)
      (fun c => c.data.regs rC + wordsFor w (acc.length + outB.length)) := by
  have hA := detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.copy rN rX] (o + (navCode π).length) hc1
    (fun c => NSerPreS w enc lenR 0 hb H R t v π acc outB.length c ∧
      c.data.regs rX = navFrom c.data.mem R π)
    (fun c => c.data.regs rC + wordsFor w (acc.length + outB.length))
    (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ => ⟨trivial, trivial⟩)
  have hAB := (detBT_seq hA hB (fun c _ ⟨hc', hX⟩ _ => hPreB c hc' hX)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec])).mono
    (Q' := WrPostS w lenR 0 acc outB) (t' := 1 + tB)
    (fun _ h => h)
    (fun _ _ _ hq => wrPost_toWrPostS 0 (show WrPost w lenR acc outB _ _ from
      ⟨hq.2.1, by simpa [exec] using hq.2.2.1, fun i i1 i2 i3 i4 i5 i6 i7 => by
        rw [hq.2.2.2 i i1 i2 i3 i4 i5 i6 i7]; simp [exec, i5]⟩))
    (fun _ _ _ => le_rfl) le_rfl
  exact ⟨_, (detBT_after_navSerS h13 hnav hAB).mono (fun _ h => h)
    (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) (by omega)⟩

private theorem wrConst_detBT_acc {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    (h13 : 13 ≤ lenR.val) (b : Bool) (acc : List Bool) (o : Nat)
    (hb : BlockAt p o (wrConst lenR b o)) :
    ∃ g, DetBT (spec := spec) w M p o 12 (WrPre w lenR acc [b].length) g
      (WrPost w lenR acc [b]) 16 (fun c => c.data.regs rC + wordsFor w (acc.length + [b].length)) := by
  obtain ⟨g, hg⟩ := wrConst_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 b o hb
  exact ⟨g, hg.mono (fun _ h => ⟨acc, h⟩) (fun _ _ h hq => hq acc h)
    (fun _ _ h => by rw [h.len]; rfl) le_rfl⟩

private theorem serPrefix_detBT {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    (h13 : 13 ≤ lenR.val) {tA tB : Ty S} {stk stkB hb H R o l1 l2 t1 t2 : Nat}
    {vA : tA.denote} {vB : tB.denote} {πA πB acc pre outB : List Bool}
    {g1 g2 : RAMCfg numRegs → RAMCfg numRegs}
    (hstk : stkB ≤ stk)
    (h1 : DetBT (spec := spec) w M p o l1 (WrPre w lenR acc pre.length) g1
      (WrPost w lenR acc pre) t1 (fun c => c.data.regs rC + wordsFor w (acc.length + pre.length)))
    (h2 : DetBT (spec := spec) w M p (o + l1) l2
      (NSerPreS w enc lenR stkB hb H R tB vB πB (acc ++ pre) outB.length) g2
      (WrPostS w lenR stkB (acc ++ pre) outB) t2
      (fun c => c.data.regs rC + wordsFor w ((acc ++ pre).length + outB.length)))
    (hstep : ∀ c, NSerPreS w enc lenR stk hb H R tA vA πA acc (pre ++ outB).length c →
      NavIn c.data.mem H R πB ∧ Repr w enc hb H c.data.mem tB vB (navFrom c.data.mem R πB)) :
    ∃ g, DetBT (spec := spec) w M p o (l1 + l2)
      (NSerPreS w enc lenR stk hb H R tA vA πA acc (pre ++ outB).length) g
      (WrPostS w lenR stk acc (pre ++ outB)) (t1 + t2)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (pre ++ outB).length)) := by
  have h1' := h1.mono
    (Pre' := NSerPreS w enc lenR stk hb H R tA vA πA acc (pre ++ outB).length)
    (Q' := WrPostS w lenR stk acc pre)
    (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (pre ++ outB).length))
    (fun _ hc' => wrPre_mono hc'.wrPre (by simp))
    (fun _ _ _ hq => wrPost_toWrPostS stk hq)
    (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp)) _) le_rfl
  have h2' := h2.mono
    (Pre' := NSerPreS w enc lenR stk hb H R tB vB πB (acc ++ pre) outB.length)
    (Q' := WrPostS w lenR stk (acc ++ pre) outB)
    (B' := fun c => c.data.regs rC + wordsFor w ((acc ++ pre).length + outB.length))
    (fun _ hc' => hc'.mono_stk hstk)
    (fun _ _ _ hq => hq.mono_stk hstk)
    (fun _ _ _ => le_rfl) le_rfl
  have h12 := (detBT_seq h1' h2'
    (fun c _ hc' hq1 => by
      obtain ⟨hnavB, hrepB⟩ := hstep c hc'
      have hlen : (pre ++ outB).length = pre.length + outB.length := List.length_append
      exact nserPreS_after_postS h13 (hlen ▸ hc'.wrPre) hc'.root hc'.hpLeC hnavB hrepB hq1)
    (fun _ _ _ => le_rfl)
    (fun c _ _ hq1 => by
      rw [hq1.2.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (lenR_ne h13 (by decide)).symm]
      simp only [List.length_append, Nat.add_assoc]; exact le_rfl)).mono
    (fun _ h => h) (fun _ _ hc' ⟨hq1, hq2⟩ => wrPostS_trans h13 hc'.wrPre.wpos hq1 hq2)
    (fun _ _ _ => le_rfl) le_rfl
  exact ⟨_, h12⟩

private theorem serLoadTag_detBT {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    (h13 : 13 ≤ lenR.val) {tA tB : Ty S} {stk hb H R o L tI : Nat}
    {v : (Ty.sum tA tB).denote} {π acc new : List Bool} {gI : RAMCfg numRegs → RAMCfg numRegs}
    (hnav : BlockAt p o (navCode π))
    (hc1 : BlockAt p (o + (navCode π).length) [RAMInstr.load rT rX])
    (hI : DetBT (spec := spec) w M p (o + (navCode π).length + 1) L
      (fun c => NSerPreS w enc lenR stk hb H R (.sum tA tB) v π acc new.length c ∧
        c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
      gI (WrPostS w lenR stk acc new) tI
      (fun c => c.data.regs rC + wordsFor w (acc.length + new.length))) :
    ∃ g, DetBT (spec := spec) w M p o ((navCode π).length + (1 + L))
      (NSerPreS w enc lenR stk hb H R (.sum tA tB) v π acc new.length) g
      (WrPostS w lenR stk acc new) ((navCode π).length + (1 + tI))
      (fun c => c.data.regs rC + wordsFor w (acc.length + new.length)) := by
  have hLd := detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.load rT rX] (o + (navCode π).length) hc1
    (fun c => NSerPreS w enc lenR stk hb H R (.sum tA tB) v π acc new.length c ∧
      c.data.regs rX = navFrom c.data.mem R π)
    (fun c => c.data.regs rC + wordsFor w (acc.length + new.length))
    (fun _ _ => by simp [SafeAll, Safe])
    (fun c _ ⟨hc', hX⟩ => by
      have hxH : navFrom c.data.mem R π + 2 ≤ H := by cases v <;> exact hc'.repr.2.2.1
      have := hc'.hpLeC
      exact ⟨by simp [InstrTouchedBelow, hX]; omega, trivial⟩)
  have hLdI := (detBT_seq hLd hI
    (fun c _ ⟨hc', hX⟩ _ => by
      refine ⟨⟨⟨hc'.wrPre.wpos, by simp [exec, hc'.wrPre.one], by simp [exec, hc'.wrPre.zero],
        by simp [exec, hc'.wrPre.wr], by simpa [exec] using hc'.wrPre.words,
        by simp [exec, lenR_ne (i := rT) h13 (by decide), hc'.wrPre.len],
        by simpa [exec] using hc'.wrPre.fit⟩,
        by simp [exec, hc'.root], by simpa [exec] using hc'.hpLeC,
        by simpa [exec] using hc'.navIn, by simpa [exec] using hc'.repr⟩,
        by simp [exec, hX]⟩)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec])).mono
    (Q' := WrPostS w lenR stk acc new)
    (fun _ h => h) (fun _ _ _ ⟨_, hq2⟩ =>
      ⟨hq2.1, by simpa [exec] using hq2.2.1, by simpa [exec] using hq2.2.2.1,
        fun i i1 i2 i3 i4 i5 i6 i7 => by rw [hq2.2.2.2 i i1 i2 i3 i4 i5 i6 i7]; simp [exec, i2]⟩)
    (fun _ _ _ => le_rfl) le_rfl
  exact ⟨_, detBT_after_navSerS h13 hnav hLdI⟩

/-! ### 1.1 List serializer helpers (`serListPre`, `serListB1`, `serListB2`, `serListPostR`) -/

private def serEncPre {α : Type} (f : α → List Bool) (xs : List α) : List Bool :=
  (xs.map fun a => true :: f a).flatten

private theorem serEncPre_take_succ {α : Type} (f : α → List Bool) (l : List α) (j : Nat)
    (hj : j < l.length) :
    serEncPre f (l.take (j + 1)) = serEncPre f (l.take j) ++ (true :: f l[j]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
  simp only [serEncPre, List.map_append, List.flatten_append, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil]

private theorem serEncPre_full {α : Type} (f : α → List Bool) (l : List α) :
    serEncPre f l ++ [false] = encList f l := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
      simp only [serEncPre, List.map_cons, List.flatten_cons, encList, List.cons_append,
        List.append_assoc] at ih ⊢
      rw [ih]

private theorem serEncPre_le_encList {α : Type} (f : α → List Bool) (l : List α) (m : Nat) :
    (serEncPre f (l.take m)).length + 1 ≤ (encList f l).length := by
  have h1 : ∀ (xs ys : List α), serEncPre f (xs ++ ys) = serEncPre f xs ++ serEncPre f ys := by
    intro xs ys; simp [serEncPre]
  have h2 := congrArg List.length (serEncPre_full f l)
  conv_lhs at h2 => rw [← List.take_append_drop m l, h1]
  simp only [List.length_append, List.length_singleton] at h2
  omega

private theorem serEncPre_step_le {α : Type} (f : α → List Bool) (l : List α) (j : Nat)
    (hj : j < l.length) :
    (serEncPre f (l.take j)).length + 1 + (f l[j]).length + 1 ≤ (encList f l).length := by
  have h1 := serEncPre_take_succ f l j hj
  have h2 := serEncPre_le_encList f l (j + 1)
  rw [h1, List.length_append, List.length_cons] at h2
  omega

private def serListT {α : Type} (tA : α → Nat) (l : List α) (k : Nat) : Nat :=
  7 + (16 + ((l.reverse[k]?.map tA).getD 0 + 7))

private theorem loopT_serListT {α : Type} (tA : α → Nat) (l : List α) :
    loopT (serListT tA l) l.length = (l.map fun a => tA a + 32).sum + 1 := by
  unfold loopT serListT
  congr 1
  rw [← List.sum_reverse (l.map _), ← List.map_reverse]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 _
  simp only [List.length_map, List.length_range] at h1
  simp [List.getElem?_eq_getElem (by simpa using h1 : i < l.reverse.length)]
  omega

private theorem serListPre_facts (stkA : Nat) (c : RAMCfg numRegs)
    (h1 : c.data.regs rONE = 1) (hX1 : c.data.regs rX + 1 < c.data.regs rC - (stkA + 3)) :
    (execs (serListPre stkA) c).data.mem =
      Function.update c.data.mem (c.data.regs rC - (stkA + 3)) (c.data.regs rR) ∧
    (execs (serListPre stkA) c).data.regs rN = c.data.mem (c.data.regs rX) ∧
    (execs (serListPre stkA) c).data.regs rT = c.data.mem (c.data.regs rX + 1) ∧
    (∀ i, i ≠ rD → i ≠ rN → i ≠ rT →
      (execs (serListPre stkA) c).data.regs i = c.data.regs i) := by
  have hne0 : c.data.regs rX ≠ c.data.regs rC - (stkA + 3) := by omega
  have hne1 : c.data.regs rX + 1 ≠ c.data.regs rC - (stkA + 3) := by omega
  refine ⟨?_, ?_, ?_, fun i h2 h3 h4 => ?_⟩ <;>
    simp +decide [serListPre, exec, set_regs, RAMBinOp.eval, Function.update_of_ne, *]

private theorem serListB1_facts (stkA : Nat) (c : RAMCfg numRegs)
    (h1 : c.data.regs rONE = 1) (hC : stkA + 3 ≤ c.data.regs rC)
    (hT : c.data.regs rT < c.data.regs rC - (stkA + 3)) :
    (execs (serListB1 stkA) c).data.mem =
      Function.update
        (Function.update c.data.mem (c.data.regs rC - (stkA + 2)) (c.data.regs rT))
        (c.data.regs rC - (stkA + 1)) (c.data.regs rN - 1) ∧
    (execs (serListB1 stkA) c).data.regs rR = c.data.mem (c.data.regs rT) ∧
    (∀ i, i ≠ rD → i ≠ rN → i ≠ rR →
      (execs (serListB1 stkA) c).data.regs i = c.data.regs i) := by
  have hsub : c.data.regs rC - (stkA + 2) + 1 = c.data.regs rC - (stkA + 1) := by omega
  have hne1 : c.data.regs rT ≠ c.data.regs rC - (stkA + 2) := by omega
  have hne2 : c.data.regs rT ≠ c.data.regs rC - (stkA + 1) := by omega
  refine ⟨?_, ?_, fun i h2 h3 h4 => ?_⟩ <;>
    simp +decide [serListB1, exec, set_regs, RAMBinOp.eval, Function.update_of_ne, *]

private theorem serListB2_facts (stkA : Nat) (c : RAMCfg numRegs)
    (h1 : c.data.regs rONE = 1) (hC : stkA + 3 ≤ c.data.regs rC) :
    (execs (serListB2 stkA) c).data.mem = c.data.mem ∧
    (execs (serListB2 stkA) c).data.regs rT =
      c.data.mem (c.data.mem (c.data.regs rC - (stkA + 2)) + 1) ∧
    (execs (serListB2 stkA) c).data.regs rN = c.data.mem (c.data.regs rC - (stkA + 1)) ∧
    (∀ i, i ≠ rD → i ≠ rT → i ≠ rN →
      (execs (serListB2 stkA) c).data.regs i = c.data.regs i) := by
  have hsub : c.data.regs rC - (stkA + 2) + 1 = c.data.regs rC - (stkA + 1) := by omega
  refine ⟨?_, ?_, ?_, fun i h2 h3 h4 => ?_⟩ <;>
    simp +decide [serListB2, exec, set_regs, RAMBinOp.eval, *]

private theorem serListPostR_facts (stkA : Nat) (c : RAMCfg numRegs) :
    (execs (serListPostR stkA) c).data.mem = c.data.mem ∧
    (execs (serListPostR stkA) c).data.regs rR = c.data.mem (c.data.regs rC - (stkA + 3)) ∧
    (∀ i, i ≠ rD → i ≠ rR →
      (execs (serListPostR stkA) c).data.regs i = c.data.regs i) := by
  refine ⟨?_, ?_, fun i h2 h3 => ?_⟩ <;>
    simp +decide [serListPostR, exec, set_regs, RAMBinOp.eval, *]

/-! ### 1.2 Standalone Serializer Combinator Soundness Theorems -/

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}

private theorem serBase_detBT (h13 : 13 ≤ lenR.val) (b : S.Base) (π : List Bool)
    (o hb H R : Nat) (v : S.den b) (acc : List Bool)
    (hc : BlockAt p o (navCode π ++ RAMInstr.copy rN rX :: wrBlob lenR (o + (navCode π).length + 1))) :
    ∃ g, DetBT (spec := spec) w M p o ((navCode π).length + 28)
      (NSerPreS w enc lenR 0 hb H R (.base b) v π acc (enc b v).length) g
      (WrPostS w lenR 0 acc (enc b v)) ((navCode π).length + 1 + (24 * (enc b v).length + 16))
      (fun c => c.data.regs rC + wordsFor w (acc.length + (enc b v).length)) := by
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hc1, hc2⟩ := blockAt_app (b₁ := [RAMInstr.copy rN rX]) hrest rfl
  rw [List.length_singleton] at hc2
  obtain ⟨_, hB⟩ := detBT_param (spec := spec) (w := w) (M := M) (p := p)
    (o := o + (navCode π).length + 1) (len := 27) (t := 24 * (enc b v).length + 16)
    (fun d => ∃ x, WrPre w lenR acc (enc b v).length d ∧ d.data.regs rN = x ∧
      BlobAt w d.data.mem hb H x (enc b v) ∧ H ≤ d.data.regs rC ∧
      Fits w (x + 1 + (enc b v).length))
    (fun d => d.data.regs rN)
    (fun x d => WrPre w lenR acc (enc b v).length d ∧ d.data.regs rN = x ∧
      BlobAt w d.data.mem hb H x (enc b v) ∧ H ≤ d.data.regs rC ∧
      Fits w (x + 1 + (enc b v).length))
    (WrPost w lenR acc (enc b v))
    (fun c => c.data.regs rC + wordsFor w (acc.length + (enc b v).length))
    (fun _ ⟨_, h1, h2, h3, h4, h5⟩ => by subst h2; exact ⟨h1, rfl, h3, h4, h5⟩) fun x =>
      wrBlob_detBT (spec := spec) (w := w) (M := M) (p := p) lenR hb H x (enc b v) acc _ h13 hc2
  exact nserS_copyN_detBT h13 π hnav hc1 hB fun c hc' hX => by
    obtain ⟨_, _, hBl⟩ := hc'.repr; have := hBl.2.2.1; have := hc'.hpLeC
    exact ⟨navFrom c.data.mem R π, wrPre_copy_rN_S h13 hc'.wrPre, by simp [exec, hX],
      by simpa [exec] using hBl, by simpa [exec] using hc'.hpLeC,
      fits_mono hc'.wrPre.fit (by omega)⟩

private theorem serProd_detBT (h13 : 13 ≤ lenR.val) {tA tB : Ty S}
    (A : WireSchema S tA) (B : WireSchema S tB) (π : List Bool) (o hb H R : Nat)
    (v : tA.denote × tB.denote) (acc : List Bool)
    {gA gB : RAMCfg numRegs → RAMCfg numRegs}
    (hA : DetBT (spec := spec) w M p o (A.serLen (π ++ [false]))
      (NSerPreS w enc lenR A.serStk hb H R tA v.1 (π ++ [false]) acc (A.encode enc v.1).length) gA
      (WrPostS w lenR A.serStk acc (A.encode enc v.1)) (A.serTime enc (π ++ [false]) v.1)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (A.encode enc v.1).length)))
    (hB : DetBT (spec := spec) w M p (o + A.serLen (π ++ [false])) (B.serLen (π ++ [true]))
      (NSerPreS w enc lenR B.serStk hb H R tB v.2 (π ++ [true]) (acc ++ A.encode enc v.1)
        (B.encode enc v.2).length) gB
      (WrPostS w lenR B.serStk (acc ++ A.encode enc v.1) (B.encode enc v.2))
      (B.serTime enc (π ++ [true]) v.2)
      (fun c => c.data.regs rC +
        wordsFor w ((acc ++ A.encode enc v.1).length + (B.encode enc v.2).length))) :
    ∃ g, DetBT (spec := spec) w M p o (A.serLen (π ++ [false]) + B.serLen (π ++ [true]))
      (NSerPreS w enc lenR (max A.serStk B.serStk) hb H R (.prod tA tB) v π acc
        (A.encode enc v.1 ++ B.encode enc v.2).length) g
      (WrPostS w lenR (max A.serStk B.serStk) acc (A.encode enc v.1 ++ B.encode enc v.2))
      (A.serTime enc (π ++ [false]) v.1 + B.serTime enc (π ++ [true]) v.2)
      (fun c => c.data.regs rC +
        wordsFor w (acc.length + (A.encode enc v.1 ++ B.encode enc v.2).length)) := by
  have hA' := hA.mono
    (Pre' := NSerPreS w enc lenR (max A.serStk B.serStk) hb H R (.prod tA tB) v π acc
      (A.encode enc v.1 ++ B.encode enc v.2).length)
    (Q' := WrPostS w lenR (max A.serStk B.serStk) acc (A.encode enc v.1))
    (B' := fun c => c.data.regs rC +
      wordsFor w (acc.length + (A.encode enc v.1 ++ B.encode enc v.2).length))
    (fun _ hc' => by
      obtain ⟨_, _, hxH, hr1, _⟩ := hc'.repr
      exact ⟨wrPre_mono hc'.wrPre (by simp), hc'.root, by have := hc'.hpLeC; omega,
        navIn_append _ _ _ _ false hc'.navIn (by simp; omega),
        by simpa [navFrom_append, navFrom] using hr1⟩)
    (fun _ _ _ hq => hq.mono_stk (le_max_left _ _))
    (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp)) _) le_rfl
  have hB' := hB.mono
    (Pre' := NSerPreS w enc lenR (max A.serStk B.serStk) hb H R tB v.2 (π ++ [true])
      (acc ++ A.encode enc v.1) (B.encode enc v.2).length)
    (Q' := WrPostS w lenR (max A.serStk B.serStk) (acc ++ A.encode enc v.1) (B.encode enc v.2))
    (B' := fun c => c.data.regs rC +
      wordsFor w ((acc ++ A.encode enc v.1).length + (B.encode enc v.2).length))
    (fun _ hc' => hc'.mono_stk (le_max_right _ _))
    (fun _ _ _ hq => hq.mono_stk (le_max_right _ _))
    (fun _ _ _ => le_rfl) le_rfl
  have h12 := detBT_seq hA' hB'
    (fun _ _ hc' hq1 => by
      obtain ⟨_, _, hxH, _, hr2⟩ := hc'.repr
      have hlen : (A.encode enc v.1 ++ B.encode enc v.2).length =
          (A.encode enc v.1).length + (B.encode enc v.2).length := List.length_append
      exact nserPreS_after_postS h13 (hlen ▸ hc'.wrPre) hc'.root hc'.hpLeC
        (navIn_append _ _ _ _ true hc'.navIn (by simp; omega))
        (by simpa [navFrom_append, navFrom] using hr2) hq1)
    (fun _ _ _ => le_rfl)
    (fun c _ _ hq1 => by
      rw [hq1.2.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (lenR_ne h13 (by decide)).symm]
      simp only [List.length_append, Nat.add_assoc]; exact le_rfl)
  exact ⟨_, h12.mono (fun _ h => h)
    (fun _ _ hc' ⟨hq1, hq2⟩ => wrPostS_trans h13 hc'.wrPre.wpos hq1 hq2)
    (fun _ _ _ => le_rfl) le_rfl⟩

private theorem serOpt_detBT (h13 : 13 ≤ lenR.val) {tA : Ty S}
    (A : WireSchema S tA) (π : List Bool) (o hb H R : Nat)
    (v : Option tA.denote) (acc : List Bool)
    (hc : BlockAt p o (compileSerCode lenR (.opt A) π o))
    (hIH : ∀ a, v = some a →
      BlockAt p (o + (navCode π).length + 1 + 12)
        (compileSerCode lenR A (π ++ [false]) (o + (navCode π).length + 1 + 12)) →
      ∃ g, DetBT (spec := spec) w M p (o + (navCode π).length + 1 + 12) (A.serLen (π ++ [false]))
        (NSerPreS w enc lenR A.serStk hb H R tA a (π ++ [false]) (acc ++ [true])
          (A.encode enc a).length) g
        (WrPostS w lenR A.serStk (acc ++ [true]) (A.encode enc a))
        (A.serTime enc (π ++ [false]) a)
        (fun c => c.data.regs rC + wordsFor w ((acc ++ [true]).length + (A.encode enc a).length))) :
    ∃ g, DetBT (spec := spec) w M p o ((WireSchema.opt A).serLen π)
      (NSerPreS w enc lenR A.serStk hb H R (.opt tA) v π acc ((WireSchema.opt A).encode enc v).length)
      g (WrPostS w lenR A.serStk acc ((WireSchema.opt A).encode enc v))
      ((WireSchema.opt A).serTime enc π v)
      (fun c => c.data.regs rC +
        wordsFor w (acc.length + ((WireSchema.opt A).encode enc v).length)) := by
  obtain ⟨hnav, hite⟩ := blockAt_app hc rfl
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  have hEl : (wrConst lenR true (o + (navCode π).length + 1) ++
      compileSerCode lenR A (π ++ [false]) (o + (navCode π).length + 1 + 12)).length =
      12 + A.serLen (π ++ [false]) := by
    simp [wrConst_length, compileSerCode_length]
  have hTl : (wrConst lenR false (o + (navCode π).length +
      (12 + A.serLen (π ++ [false])) + 2)).length = 12 := wrConst_length _ _ _
  simp only [hEl, hTl] at hbr hj hT
  cases v with
  | none =>
      obtain ⟨_, hF⟩ := wrConst_detBT_acc (spec := spec) (w := w) (M := M) (p := p) h13 false acc _ hT
      have hF' := hF.mono
        (Pre' := NSerPreS w enc lenR A.serStk hb H R (.opt tA) none π acc 1)
        (Q' := WrPostS w lenR A.serStk acc [false])
        (B' := fun c => c.data.regs rC + wordsFor w (acc.length + 1))
        (fun _ hc' => hc'.wrPre)
        (fun _ _ _ hq => wrPost_toWrPostS A.serStk hq)
        (fun _ _ _ => le_rfl) le_rfl
      have hI := (detBT_ite_true (.eq rX rZ)
        (Pre := fun c => NSerPreS w enc lenR A.serStk hb H R (.opt tA) none π acc 1 c ∧
          c.data.regs rX = navFrom c.data.mem R π)
        hbr hj hF'
        (fun _ _ ⟨hc', hX⟩ => by
          have hz : navFrom _ R π = 0 := hc'.repr
          simp [condHolds, hX, hz, hc'.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _)
        (fun _ _ _ => le_rfl)).mono
        (fun _ h => h) (fun _ _ _ hq => wrPostS_data (goto_data _ _).symm rfl hq)
        (fun _ _ _ => le_rfl) le_rfl
      exact ⟨_, detBT_after_navSerS h13 hnav hI⟩
  | some a =>
      obtain ⟨hb1, hb2⟩ := blockAt_app hE (wrConst_length lenR true _)
      obtain ⟨_, h1⟩ := wrConst_detBT_acc (spec := spec) (w := w) (M := M) (p := p) h13 true acc _ hb1
      obtain ⟨_, hA⟩ := hIH a rfl hb2
      obtain ⟨_, h12⟩ := serPrefix_detBT h13 (tA := .opt tA) (vA := some a) (πA := π) le_rfl h1 hA
        (fun _ hc' => by
          obtain ⟨_, _, hxH, hr⟩ := hc'.repr
          exact ⟨navIn_append _ _ _ _ false hc'.navIn (by simp; omega),
            by simpa [navFrom_append, navFrom] using hr⟩)
      have hI := (detBT_ite_false (.eq rX rZ)
        (Pre := fun c => NSerPreS w enc lenR A.serStk hb H R (.opt tA) (some a) π acc
          ([true] ++ A.encode enc a).length c ∧ c.data.regs rX = navFrom c.data.mem R π)
        hbr hj h12
        (fun c _ ⟨hc', hX⟩ => by
          have hpos : 0 < navFrom c.data.mem R π := hc'.repr.1
          have hne : navFrom c.data.mem R π ≠ 0 := by omega
          simp [condHolds, hX, hne, hc'.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _)
        (fun _ _ _ => le_rfl)).mono (t' := 18 + A.serTime enc (π ++ [false]) a)
        (fun _ h => h)
        (fun _ _ _ hq => wrPostS_data (goto_data _ _).symm (goto_data _ _) hq)
        (fun _ _ _ => le_rfl) (by omega)
      exact ⟨_, (detBT_after_navSerS h13 hnav hI).mono (fun _ h => h)
        (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) (by simp only [WireSchema.serTime]; omega)⟩

private theorem serSum_detBT (h13 : 13 ≤ lenR.val) {tA tB : Ty S}
    (A : WireSchema S tA) (B : WireSchema S tB) (π : List Bool) (o hb H R : Nat)
    (v : tA.denote ⊕ tB.denote) (acc : List Bool)
    (hc : BlockAt p o (compileSerCode lenR (.sum A B) π o))
    (hIHA : ∀ a, v = .inl a →
      BlockAt p (o + (navCode π).length + 1 + (12 + B.serLen (π ++ [true])) + 2 + 12)
        (compileSerCode lenR A (π ++ [true])
          (o + (navCode π).length + 1 + (12 + B.serLen (π ++ [true])) + 2 + 12)) →
      ∃ g, DetBT (spec := spec) w M p
        (o + (navCode π).length + 1 + (12 + B.serLen (π ++ [true])) + 2 + 12)
        (A.serLen (π ++ [true]))
        (NSerPreS w enc lenR A.serStk hb H R tA a (π ++ [true]) (acc ++ [false])
          (A.encode enc a).length) g
        (WrPostS w lenR A.serStk (acc ++ [false]) (A.encode enc a))
        (A.serTime enc (π ++ [true]) a)
        (fun c => c.data.regs rC + wordsFor w ((acc ++ [false]).length + (A.encode enc a).length)))
    (hIHB : ∀ b, v = .inr b →
      BlockAt p (o + (navCode π).length + 1 + 1 + 12)
        (compileSerCode lenR B (π ++ [true]) (o + (navCode π).length + 1 + 1 + 12)) →
      ∃ g, DetBT (spec := spec) w M p (o + (navCode π).length + 1 + 1 + 12)
        (B.serLen (π ++ [true]))
        (NSerPreS w enc lenR B.serStk hb H R tB b (π ++ [true]) (acc ++ [true])
          (B.encode enc b).length) g
        (WrPostS w lenR B.serStk (acc ++ [true]) (B.encode enc b))
        (B.serTime enc (π ++ [true]) b)
        (fun c => c.data.regs rC + wordsFor w ((acc ++ [true]).length + (B.encode enc b).length))) :
    ∃ g, DetBT (spec := spec) w M p o ((WireSchema.sum A B).serLen π)
      (NSerPreS w enc lenR (max A.serStk B.serStk) hb H R (.sum tA tB) v π acc
        ((WireSchema.sum A B).encode enc v).length) g
      (WrPostS w lenR (max A.serStk B.serStk) acc ((WireSchema.sum A B).encode enc v))
      ((WireSchema.sum A B).serTime enc π v)
      (fun c => c.data.regs rC +
        wordsFor w (acc.length + ((WireSchema.sum A B).encode enc v).length)) := by
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hc1, hite⟩ := blockAt_cons hrest
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  have hEl : (wrConst lenR true (o + (navCode π).length + 1 + 1) ++
      compileSerCode lenR B (π ++ [true]) (o + (navCode π).length + 1 + 1 + 12)).length =
      12 + B.serLen (π ++ [true]) := by
    simp [wrConst_length, compileSerCode_length]
  have hTl : (wrConst lenR false (o + (navCode π).length + 1 +
      (12 + B.serLen (π ++ [true])) + 2) ++
      compileSerCode lenR A (π ++ [true]) (o + (navCode π).length + 1 +
      (12 + B.serLen (π ++ [true])) + 2 + 12)).length =
      12 + A.serLen (π ++ [true]) := by
    simp [wrConst_length, compileSerCode_length]
  simp only [hEl, hTl] at hbr hj hT
  cases v with
  | inl a =>
      obtain ⟨hb1, hb2⟩ := blockAt_app hT (wrConst_length lenR false _)
      obtain ⟨_, h1⟩ := wrConst_detBT_acc (spec := spec) (w := w) (M := M) (p := p) h13 false acc _ hb1
      obtain ⟨_, hA⟩ := hIHA a rfl hb2
      obtain ⟨_, h12⟩ := serPrefix_detBT h13 (tA := .sum tA tB) (vA := .inl a) (πA := π)
        (le_max_left _ _) h1 hA
        (fun _ hc' => by
          obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr
          exact ⟨navIn_append _ _ _ _ true hc'.navIn (by simp; omega),
            by simpa [navFrom_append, navFrom] using hr⟩)
      have hI := (detBT_ite_true (.eq rT rZ)
        (Pre := fun c => NSerPreS w enc lenR (max A.serStk B.serStk) hb H R (.sum tA tB) (.inl a)
          π acc ([false] ++ A.encode enc a).length c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        hbr hj h12
        (fun _ _ ⟨hc', hT0⟩ => by
          have htag : _ = 0 := hc'.repr.2.2.2.1
          simp [condHolds, hT0, htag, hc'.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _)
        (fun _ _ _ => le_rfl)).mono (t' := 18 + A.serTime enc (π ++ [true]) a)
        (fun _ h => h) (fun _ _ _ hq => wrPostS_data (goto_data _ _).symm rfl hq)
        (fun _ _ _ => le_rfl) (by omega)
      obtain ⟨g, hg⟩ := serLoadTag_detBT h13 hnav hc1 hI
      exact ⟨g, hg.mono (fun _ h => h) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl)
        (by simp only [WireSchema.serTime]; omega)⟩
  | inr b =>
      obtain ⟨hb1, hb2⟩ := blockAt_app hE (wrConst_length lenR true _)
      obtain ⟨_, h1⟩ := wrConst_detBT_acc (spec := spec) (w := w) (M := M) (p := p) h13 true acc _ hb1
      obtain ⟨_, hB⟩ := hIHB b rfl hb2
      obtain ⟨_, h12⟩ := serPrefix_detBT h13 (tA := .sum tA tB) (vA := .inr b) (πA := π)
        (le_max_right _ _) h1 hB
        (fun _ hc' => by
          obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr
          exact ⟨navIn_append _ _ _ _ true hc'.navIn (by simp; omega),
            by simpa [navFrom_append, navFrom] using hr⟩)
      have hI := (detBT_ite_false (.eq rT rZ)
        (Pre := fun c => NSerPreS w enc lenR (max A.serStk B.serStk) hb H R (.sum tA tB) (.inr b)
          π acc ([true] ++ B.encode enc b).length c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        hbr hj h12
        (fun _ _ ⟨hc', hT0⟩ => by
          have htag : _ = 1 := hc'.repr.2.2.2.1
          simp [condHolds, hT0, htag, hc'.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _)
        (fun _ _ _ => le_rfl)).mono (t' := 18 + B.serTime enc (π ++ [true]) b)
        (fun _ h => h)
        (fun _ _ _ hq => wrPostS_data (goto_data _ _).symm (goto_data _ _) hq)
        (fun _ _ _ => le_rfl) (by omega)
      obtain ⟨g, hg⟩ := serLoadTag_detBT h13 hnav hc1 hI
      exact ⟨g, hg.mono (fun _ h => h) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl)
        (by simp only [WireSchema.serTime]; omega)⟩

private theorem serList_detBT (h13 : 13 ≤ lenR.val) {tA : Ty S}
    (A : WireSchema S tA) (π : List Bool) (o hb H R : Nat)
    (l : List tA.denote) (acc : List Bool)
    (hV : ∀ x ∈ l, A.Valid enc x)
    (hc : BlockAt p o (compileSerCode lenR (.list A) π o))
    (hIH : ∀ (elem : tA.denote) (o' R' : Nat) (acc' : List Bool),
      A.Valid enc elem → BlockAt p o' (compileSerCode lenR A [] o') →
      ∃ g, DetBT (spec := spec) w M p o' (A.serLen [])
        (NSerPreS w enc lenR A.serStk hb H R' tA elem [] acc' (A.encode enc elem).length) g
        (WrPostS w lenR A.serStk acc' (A.encode enc elem)) (A.serTime enc [] elem)
        (fun c => c.data.regs rC + wordsFor w (acc'.length + (A.encode enc elem).length))) :
    ∃ g, DetBT (spec := spec) w M p o ((WireSchema.list A).serLen π)
      (NSerPreS w enc lenR (A.serStk + 3) hb H R (.list tA) l π acc
        (encList (A.encode enc) l).length) g
      (WrPostS w lenR (A.serStk + 3) acc (encList (A.encode enc) l))
      ((WireSchema.list A).serTime enc π l)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (encList (A.encode enc) l).length)) := by
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  set o1 := o + (navCode π).length
  set oL := o1 + 6
  set oP := oL + (A.serLen [] + 26 + 2)
  obtain ⟨hPreB, hrest2⟩ := blockAt_app hrest (by rfl : (serListPre A.serStk).length = 6)
  have hLoopLen : (loopC (.eq rN rZ) oL (fun o' =>
      serListB1 A.serStk ++ (wrConst lenR true (o' + 7) ++
        (compileSerCode lenR A [] (o' + 19) ++ serListB2 A.serStk)))).length =
      A.serLen [] + 26 + 2 := by
    simp [loopC_length, serListB1, wrConst_length, compileSerCode_length, serListB2]; omega
  obtain ⟨hLoopB, hPostB⟩ := blockAt_app hrest2 hLoopLen
  obtain ⟨hbr, hj, hBodyB⟩ := loopC_parts hLoopB
  have hBLen : (serListB1 A.serStk ++ (wrConst lenR true (oL + 1 + 7) ++
      (compileSerCode lenR A [] (oL + 1 + 19) ++ serListB2 A.serStk))).length =
      A.serLen [] + 26 := by
    simp [serListB1, wrConst_length, compileSerCode_length, serListB2]; omega
  rw [hBLen] at hbr hj
  obtain ⟨hPRB, hFB⟩ := blockAt_app hPostB (by rfl : (serListPostR A.serStk).length = 3)
  have hCore : ∃ g, DetBT (spec := spec) w M p o1 (6 + ((A.serLen [] + 26 + 2) + (3 + 12)))
      (fun c => NSerPreS w enc lenR (A.serStk + 3) hb H R (.list tA) l π acc
        (encList (A.encode enc) l).length c ∧ c.data.regs rX = navFrom c.data.mem R π) g
      (WrPostS w lenR (A.serStk + 3) acc (encList (A.encode enc) l))
      (26 + (l.map fun a => A.serTime enc [] a + 32).sum)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (encList (A.encode enc) l).length)) := by
    refine detBT_point _ _ _ (fun c0 _ ⟨hc0, hX0⟩ => ?_)
    set B₀ := c0.data.regs rC + wordsFor w (acc.length + (encList (A.encode enc) l).length)
    set x0 := navFrom c0.data.mem R π
    obtain ⟨hx0Pos, hx0Lo, hx0Hi, hlen0, hfitL, hcells0⟩ := hc0.repr
    have hCstk : H + (A.serStk + 3) ≤ c0.data.regs rC := hc0.hpLeC
    have hstkFit : Fits w (A.serStk + 3) := fits_mono hc0.wrPre.fit (by omega)
    have hPreD := detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      (serListPre A.serStk) o1 hPreB (fun c => c = c0) (fun _ => B₀)
      (fun c h => h ▸ by
        simp +decide [serListPre, SafeAll, Safe, exec, set_regs, RAMBinOp.eval,
          hc0.wrPre.one, hX0]
        exact ⟨hstkFit, fits_mono hc0.wrPre.fit (by omega),
          fits_mono hc0.wrPre.fit (by omega)⟩)
      (fun c _ h => h ▸ by
        simp +decide [serListPre, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
          RAMBinOp.eval, hc0.wrPre.one, hX0]
        exact ⟨by omega, by omega, by omega⟩)
    let Inv : Nat → RAMCfg numRegs → Prop := fun k c =>
      k ≤ l.length ∧
      c.data.regs rN = k ∧
      (0 < k → c.data.regs rT = cellPtr c0.data.mem (c0.data.mem (x0 + 1)) (l.length - k)) ∧
      c.data.mem (c0.data.regs rC - (A.serStk + 3)) = R ∧
      c.data.regs lenR = (acc ++ serEncPre (A.encode enc) (l.take (l.length - k))).length ∧
      (∀ a, a < c0.data.regs rC - (A.serStk + 3) → c.data.mem a = c0.data.mem a) ∧
      (∀ a, c0.data.regs rC ≤ a → c.data.mem a =
        writeWords c0.data.mem (c0.data.regs rC)
          (packBits w (acc ++ serEncPre (A.encode enc) (l.take (l.length - k)))) a) ∧
      (∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ rR → i ≠ lenR →
        c.data.regs i = c0.data.regs i)
    have hB : ∀ k, ∃ gB, DetBT (spec := spec) w M p (oL + 1) (A.serLen [] + 26)
        (Inv (k + 1)) gB (fun _ c' => Inv k c') (serListT (A.serTime enc []) l k)
        (fun _ => B₀) := by
      intro k
      by_cases hk : k + 1 ≤ l.length
      swap
      · exact ⟨id, (detBT_vac (oL + 1) (A.serLen [] + 26) _ id (fun _ _ => False) _).mono
          (fun _ h => hk h.1) (fun _ _ h _ => (hk h.1).elim) (fun _ _ _ => le_rfl) le_rfl⟩
      · set idx := l.length - (k + 1)
        have hidx : idx < l.length := by omega
        have hrev : (l.reverse[k]?.map (A.serTime enc [])).getD 0 = A.serTime enc [] l[idx] := by
          rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_reverse]
          simp only [Option.map_some, Option.getD_some]
          congr 2; omega
        obtain ⟨hB1, hBrest⟩ := blockAt_app hBodyB (by rfl : (serListB1 A.serStk).length = 7)
        obtain ⟨hWrT, hBrest2⟩ := blockAt_app hBrest (wrConst_length lenR true _)
        obtain ⟨hAE, hB2⟩ := blockAt_app hBrest2 (compileSerCode_length lenR A [] _)
        have hElemV : A.Valid enc l[idx] := hV l[idx] (List.getElem_mem hidx)
        obtain ⟨hcellLo, hcellHi, hcellRep⟩ := hcells0 idx hidx
        set cur := cellPtr c0.data.mem (c0.data.mem (x0 + 1)) idx
        have hB1D := detBT_straight (spec := spec) (w := w) (M := M) (p := p)
          (serListB1 A.serStk) (oL + 1) hB1 (Inv (k + 1)) (fun _ => B₀)
          (fun c hc => by
            obtain ⟨_, hN, hT, _, _, _, _, hr⟩ := hc
            have h1 := (hr rONE (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hc0.wrPre.one
            have hC := hr rC (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (lenR_ne h13 (by decide)).symm
            simp +decide [serListB1, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1, hC, hN]
            exact ⟨fits_mono hstkFit (by omega), fits_mono hc0.wrPre.fit (by omega),
              fits_mono hc0.wrPre.fit (by omega), fits_mono hfitL (by omega)⟩)
          (fun c _ hc => by
            obtain ⟨_, _, hT, _, _, _, _, hr⟩ := hc
            have h1 := (hr rONE (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hc0.wrPre.one
            have hC := hr rC (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (lenR_ne h13 (by decide)).symm
            have hTv : c.data.regs rT = cur := hT (Nat.succ_pos k)
            simp +decide [serListB1, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
              RAMBinOp.eval, h1, hC, hTv]
            exact ⟨by omega, by omega, by omega⟩)
        obtain ⟨gWr, hWrTD⟩ := wrConst_detBT (spec := spec) (w := w) (M := M) (p := p)
          lenR h13 true (oL + 1 + 7) hWrT
        have hAE' : BlockAt p (oL + 1 + 19) (compileSerCode lenR A [] (oL + 1 + 19)) := by
          rw [show oL + 1 + 19 = oL + 1 + 7 + 12 by omega]; exact hAE
        obtain ⟨gA, hAD⟩ := hIH l[idx] (oL + 1 + 19) (c0.data.mem cur)
          (acc ++ serEncPre (A.encode enc) (l.take idx) ++ [true]) hElemV hAE'
        have hB2' : BlockAt p (oL + 1 + 19 + A.serLen []) (serListB2 A.serStk) := by
          rw [show oL + 1 + 19 + A.serLen [] = oL + 1 + 7 + 12 + A.serLen [] by omega]; exact hB2
        have hB2D := detBT_straight (spec := spec) (w := w) (M := M) (p := p)
          (serListB2 A.serStk) (oL + 1 + 19 + A.serLen []) hB2'
          (fun c => c.data.regs rONE = 1 ∧ c.data.regs rC = c0.data.regs rC ∧
            c.data.mem (c0.data.regs rC - (A.serStk + 2)) = cur ∧
            c.data.mem (c0.data.regs rC - (A.serStk + 1)) = k) (fun _ => B₀)
          (fun c ⟨h1, hC, hcur, _⟩ => by
            simp +decide [serListB2, SafeAll, Safe, exec, set_regs, RAMBinOp.eval,
              h1, hC, hcur]
            exact ⟨fits_mono hstkFit (by omega), fits_mono hc0.wrPre.fit (by omega),
              fits_mono hc0.wrPre.fit (by omega), fits_mono hc0.wrPre.fit (by omega)⟩)
          (fun c _ ⟨h1, hC, hcur, _⟩ => by
            simp +decide [serListB2, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
              RAMBinOp.eval, h1, hC, hcur]
            exact ⟨by omega, by omega, by omega⟩)
        have hPreC : ∀ c, Inv (k + 1) c →
            let c1 := execs (serListB1 A.serStk) c
            WrPre w lenR (acc ++ serEncPre (A.encode enc) (l.take idx))
              (1 + (A.encode enc l[idx]).length) c1 ∧
            c1.data.regs rC = c0.data.regs rC ∧
            c1.data.regs rR = c0.data.mem cur ∧
            c1.data.mem (c0.data.regs rC - (A.serStk + 3)) = R ∧
            c1.data.mem (c0.data.regs rC - (A.serStk + 2)) = cur ∧
            c1.data.mem (c0.data.regs rC - (A.serStk + 1)) = k ∧
            (∀ a, a < c0.data.regs rC - (A.serStk + 3) → c1.data.mem a = c0.data.mem a) ∧
            (∀ a, c0.data.regs rC ≤ a → c1.data.mem a =
              writeWords c0.data.mem (c0.data.regs rC)
                (packBits w (acc ++ serEncPre (A.encode enc) (l.take idx))) a) ∧
            (∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ rR → i ≠ lenR →
              c1.data.regs i = c0.data.regs i) := by
          intro c hc
          obtain ⟨_, hN, hT, hSavR, hLen, hLo, hHi, hReg⟩ := hc
          have h1 := (hReg rONE (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hc0.wrPre.one
          have hZ := (hReg rZ (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hc0.wrPre.zero
          have hWr := (hReg rWR (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hc0.wrPre.wr
          have hC := hReg rC (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (lenR_ne h13 (by decide)).symm
          have hTv : c.data.regs rT = cur := hT (Nat.succ_pos k)
          obtain ⟨hm1, hrR1, hro1⟩ := serListB1_facts A.serStk c h1 (by omega) (by omega)
          have hcurMem : c.data.mem cur = c0.data.mem cur := hLo cur (by omega)
          have hstepLe := serEncPre_step_le (A.encode enc) l idx hidx
          refine ⟨⟨hc0.wrPre.wpos, (hro1 rONE (by decide) (by decide) (by decide)).trans h1,
            (hro1 rZ (by decide) (by decide) (by decide)).trans hZ,
            (hro1 rWR (by decide) (by decide) (by decide)).trans hWr, ?_,
            (hro1 lenR (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide))
              (lenR_ne h13 (by decide))).trans hLen, ?_⟩,
            (hro1 rC (by decide) (by decide) (by decide)).trans hC,
            by rw [hrR1, hTv, hcurMem],
            by rw [hm1, hC, Function.update_of_ne (by omega), Function.update_of_ne (by omega), hSavR],
            by rw [hm1, hC, Function.update_of_ne (by omega), Function.update_self, hTv],
            by rw [hm1, hC, Function.update_self, hN]; rfl,
            fun a ha => by
              rw [hm1, hC, Function.update_of_ne (by omega), Function.update_of_ne (by omega), hLo a ha],
            fun a ha => by
              rw [hm1, hC, Function.update_of_ne (by omega), Function.update_of_ne (by omega), hHi a ha],
            fun i i1 i2 i3 i4 i5 i6 i7 i8 => (hro1 i i4 i5 i7).trans (hReg i i1 i2 i3 i4 i5 i6 i7 i8)⟩
          · intro j hj'
            rw [(hro1 rC (by decide) (by decide) (by decide)).trans hC, hm1, hC,
              Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              hHi (c0.data.regs rC + j) (by omega)]
            exact wordsAt_writeWords _ _ _ j hj'
          · rw [(hro1 rC (by decide) (by decide) (by decide)).trans hC, List.length_append]
            exact fits_mono hc0.wrPre.fit (by omega)
        have h12 := detBT_seq hB1D hWrTD
          (fun c _ hc _ => ⟨_, wrPre_mono (hPreC c hc).1 (by omega)⟩)
          (fun _ _ _ => le_rfl)
          (fun c _ hc _ => by
            have hp := hPreC c hc
            have hstepLe := serEncPre_step_le (A.encode enc) l idx hidx
            rw [hp.2.1, hp.1.len, List.length_append]
            exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
        have h123 := detBT_seq h12 (show DetBT (spec := spec) w M p (oL + 1 + (7 + 12)) _ _ _ _ _ _ from
          by rw [show oL + 1 + (7 + 12) = oL + 1 + 19 by omega]; exact hAD)
          (fun c _ hc ⟨_, hqT⟩ => by
            have hp := hPreC c hc
            have hwp := hqT _ (wrPre_mono hp.1 (by omega))
            have hwr2 := wrPre_after_post h13
              (show WrPre w lenR (acc ++ serEncPre (A.encode enc) (l.take idx))
                ([true].length + (A.encode enc l[idx]).length) _ from by simpa using hp.1) hwp
            have hR2 : (gWr (execs (serListB1 A.serStk) c)).data.regs rR = c0.data.mem cur :=
              (hwp.2.2 rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (lenR_ne h13 (by decide)).symm).trans hp.2.2.1
            have hC2 : (gWr (execs (serListB1 A.serStk) c)).data.regs rC = c0.data.regs rC :=
              (hwp.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (lenR_ne h13 (by decide)).symm).trans hp.2.1
            have hag : AgreeOn hb H c0.data.mem (gWr (execs (serListB1 A.serStk) c)).data.mem :=
              fun a _ ha => by
                rw [hwp.2.1, writeWords_below _ _ _ (by rw [hp.2.1]; omega),
                  hp.2.2.2.2.2.2.1 a (by omega)]
            refine ⟨hwr2, hR2, by rw [hC2]; omega, trivial, ?_⟩
            exact Repr_stable (w := w) (enc := enc) hag _ l[idx] (c0.data.mem cur) hcellRep)
          (fun _ _ _ => le_rfl)
          (fun c _ hc ⟨_, hqT⟩ => by
            have hp := hPreC c hc
            have hwp := hqT _ (wrPre_mono hp.1 (by omega))
            have hC2 : (gWr (execs (serListB1 A.serStk) c)).data.regs rC = c0.data.regs rC :=
              (hwp.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (lenR_ne h13 (by decide)).symm).trans hp.2.1
            have hstepLe := serEncPre_step_le (A.encode enc) l idx hidx
            rw [hC2]
            simp only [List.length_append, List.length_singleton]
            exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
        have hL1 : (serListB1 A.serStk).length = 7 := rfl
        have hL2 : (serListB2 A.serStk).length = 7 := rfl
        have hAllB := (detBT_seq h123
          (show DetBT (spec := spec) w M p (oL + 1 + (7 + 12 + A.serLen [])) _ _ _ _ _ _ from
            by rw [show oL + 1 + (7 + 12 + A.serLen []) = oL + 1 + 19 + A.serLen [] by omega]; exact hB2D)
          (fun c _ hc ⟨⟨_, hqT⟩, hqA⟩ => by
            have hp := hPreC c hc
            have hwp := hqT _ (wrPre_mono hp.1 (by omega))
            have hC2 : (gWr (execs (serListB1 A.serStk) c)).data.regs rC = c0.data.regs rC :=
              (hwp.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (lenR_ne h13 (by decide)).symm).trans hp.2.1
            have h1_2 : (gWr (execs (serListB1 A.serStk) c)).data.regs rONE = 1 :=
              (hwp.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (lenR_ne h13 (by decide)).symm).trans hp.1.one
            refine ⟨(hqA.2.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (lenR_ne h13 (by decide)).symm).trans h1_2,
              (hqA.2.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (lenR_ne h13 (by decide)).symm).trans hC2,
              by rw [hqA.2.1 _ (by rw [hC2]; omega), hwp.2.1,
                  writeWords_below _ _ _ (by rw [hp.2.1]; omega), hp.2.2.2.2.1],
              by rw [hqA.2.1 _ (by rw [hC2]; omega), hwp.2.1,
                  writeWords_below _ _ _ (by rw [hp.2.1]; omega), hp.2.2.2.2.2.1]⟩)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)).len_eq (l' := A.serLen [] + 26)
          (by rw [hL1, hL2]; omega)
        refine ⟨_, hAllB.mono (fun _ h => h) (fun c _ hc ⟨⟨⟨_, hqT⟩, hqA⟩, _⟩ => ?_)
          (fun _ _ _ => le_rfl)
          (by simp only [serListT, hL1, hL2, hrev]; omega)⟩
        have hp := hPreC c hc
        have hwp := hqT _ (wrPre_mono hp.1 (by omega))
        set c2 := gWr (execs (serListB1 A.serStk) c)
        set c3 := gA c2
        have hC2 : c2.data.regs rC = c0.data.regs rC :=
          (hwp.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (lenR_ne h13 (by decide)).symm).trans hp.2.1
        have h1_2 : c2.data.regs rONE = 1 :=
          (hwp.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (lenR_ne h13 (by decide)).symm).trans hp.1.one
        have hC3 : c3.data.regs rC = c0.data.regs rC :=
          (hqA.2.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (lenR_ne h13 (by decide)).symm).trans hC2
        have h1_3 : c3.data.regs rONE = 1 :=
          (hqA.2.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (lenR_ne h13 (by decide)).symm).trans h1_2
        obtain ⟨hm4, hrT4, hrN4, hro4⟩ := serListB2_facts A.serStk c3 h1_3 (by rw [hC3]; omega)
        have hMemLo3 : ∀ a, a < c0.data.regs rC - (A.serStk + 3) →
            c3.data.mem a = c0.data.mem a := fun a ha => by
          rw [hqA.2.1 a (by rw [hC2]; omega), hwp.2.1,
            writeWords_below _ _ _ (by rw [hp.2.1]; omega), hp.2.2.2.2.2.2.1 a ha]
        have hSavR3 : c3.data.mem (c0.data.regs rC - (A.serStk + 3)) = R := by
          rw [hqA.2.1 _ (by rw [hC2]; omega), hwp.2.1,
            writeWords_below _ _ _ (by rw [hp.2.1]; omega), hp.2.2.2.1]
        have hSavT3 : c3.data.mem (c0.data.regs rC - (A.serStk + 2)) = cur := by
          rw [hqA.2.1 _ (by rw [hC2]; omega), hwp.2.1,
            writeWords_below _ _ _ (by rw [hp.2.1]; omega), hp.2.2.2.2.1]
        have hSavN3 : c3.data.mem (c0.data.regs rC - (A.serStk + 1)) = k := by
          rw [hqA.2.1 _ (by rw [hC2]; omega), hwp.2.1,
            writeWords_below _ _ _ (by rw [hp.2.1]; omega), hp.2.2.2.2.2.1]
        have htake : l.length - k = idx + 1 := by omega
        have hencEq : acc ++ serEncPre (A.encode enc) (l.take idx) ++ [true] ++ A.encode enc l[idx] =
            acc ++ serEncPre (A.encode enc) (l.take (l.length - k)) := by
          rw [htake, serEncPre_take_succ (A.encode enc) l idx hidx]
          simp [List.append_assoc]
        have hMemHi3 : ∀ a, c0.data.regs rC ≤ a →
            c3.data.mem a = writeWords c0.data.mem (c0.data.regs rC)
              (packBits w (acc ++ serEncPre (A.encode enc) (l.take (l.length - k)))) a := by
          intro a ha
          rw [hqA.2.2.1 a (by rw [hC2]; exact ha), hC2, hencEq]
          have hlen1 := packBits_length_mono (w := w)
            (a := acc ++ serEncPre (A.encode enc) (l.take idx))
            (b := acc ++ serEncPre (A.encode enc) (l.take idx) ++ [true]) hc0.wrPre.wpos (by simp)
          have hlen2 := packBits_length_mono (w := w)
            (a := acc ++ serEncPre (A.encode enc) (l.take idx) ++ [true])
            (b := acc ++ serEncPre (A.encode enc) (l.take (l.length - k)))
            hc0.wrPre.wpos (by rw [← hencEq]; simp)
          simp only [writeWords]
          split_ifs with h1
          · rfl
          · rw [hwp.2.1, hp.2.1]; simp only [writeWords]
            split_ifs with h2
            · omega
            · rw [hp.2.2.2.2.2.2.2.1 a ha]; simp only [writeWords]
              split_ifs with h3
              · omega
              · rfl
        refine ⟨by omega, by rw [hrN4, hC3, hSavN3], fun _ => ?_,
          by rw [hm4, hSavR3],
          by rw [hro4 lenR (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide))
              (lenR_ne h13 (by decide)), hqA.1, hencEq],
          fun a ha => by rw [hm4, hMemLo3 a ha],
          fun a ha => by rw [hm4, hMemHi3 a ha],
          fun i i1 i2 i3 i4 i5 i6 i7 i8 => by
            rw [hro4 i i4 i2 i5, hqA.2.2.2 i i1 i2 i3 i4 i5 i6 i8,
              hwp.2.2 i i1 i2 i3 i4 i5 i6 i8, hp.2.2.2.2.2.2.2.2 i i1 i2 i3 i4 i5 i6 i7 i8]⟩
        rw [hrT4, hC3, hSavT3, hMemLo3 (cur + 1) (by omega), htake, cellPtr_succ]
    obtain ⟨gLoop, hLoopD⟩ := detBT_loopK (spec := spec) (w := w) (M := M) (p := p)
      (serListT (A.serTime enc []) l) (.eq rN rZ) Inv (fun c => c.data.regs rN)
      hbr hj (fun _ _ _ h => h)
      (fun _ _ ⟨_, hN, _, _, _, _, _, hr⟩ => by
        have hZ := (hr rZ (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hc0.wrPre.zero
        simp [condHolds, hN, hZ])
      (fun _ _ _ ⟨_, hN, _, _, _, _, _, hr⟩ => by
        have hZ := (hr rZ (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hc0.wrPre.zero
        simp [condHolds, hN, hZ])
      (fun _ _ h => h.2.1) hB l.length
    have hPostRD := detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      (serListPostR A.serStk) oP hPRB (Inv 0) (fun _ => B₀)
      (fun c hc => by
        have hC := hc.2.2.2.2.2.2.2 rC (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
        simp +decide [serListPostR, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, hC]
        exact ⟨hstkFit, fits_mono hc0.wrPre.fit (by omega)⟩)
      (fun c _ hc => by
        have hC := hc.2.2.2.2.2.2.2 rC (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
        simp +decide [serListPostR, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
          RAMBinOp.eval, hC]
        omega)
    obtain ⟨_, hFD⟩ := wrConst_detBT (spec := spec) (w := w) (M := M) (p := p)
      lenR h13 false (oP + 3) hFB
    have hPost12 := detBT_seq hPostRD hFD
      (fun c _ hc _ => by
        obtain ⟨_, _, _, _, hLen, _, hHi, hReg⟩ := hc
        obtain ⟨hm, _, hro⟩ := serListPostR_facts A.serStk c
        have hC := hReg rC (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (lenR_ne h13 (by decide)).symm
        have h1 := (hReg rONE (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hc0.wrPre.one
        have hZ := (hReg rZ (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hc0.wrPre.zero
        have hWr := (hReg rWR (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hc0.wrPre.wr
        have hfull := congrArg List.length (serEncPre_full (A.encode enc) l)
        simp only [List.length_append, List.length_singleton] at hfull
        refine ⟨acc ++ serEncPre (A.encode enc) l, ⟨hc0.wrPre.wpos,
          (hro rONE (by decide) (by decide)).trans h1,
          (hro rZ (by decide) (by decide)).trans hZ,
          (hro rWR (by decide) (by decide)).trans hWr, ?_,
          by rw [hro lenR (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide)), hLen]; simp,
          by rw [(hro rC (by decide) (by decide)).trans hC, List.length_append]
             exact fits_mono hc0.wrPre.fit (by omega)⟩⟩
        intro j hj'
        rw [(hro rC (by decide) (by decide)).trans hC, hm, hHi (c0.data.regs rC + j) (by omega)]
        simpa using wordsAt_writeWords c0.data.mem (c0.data.regs rC)
          (packBits w (acc ++ serEncPre (A.encode enc) l)) j hj')
      (fun _ _ _ => le_rfl)
      (fun c _ hc _ => by
        obtain ⟨_, _, _, _, hLen, _, _, hReg⟩ := hc
        obtain ⟨_, _, hro⟩ := serListPostR_facts A.serStk c
        have hC := hReg rC (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (lenR_ne h13 (by decide)).symm
        have hfull := congrArg List.length (serEncPre_full (A.encode enc) l)
        simp only [List.length_append, List.length_singleton] at hfull
        rw [(hro rC (by decide) (by decide)).trans hC,
          hro lenR (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide)), hLen]
        simp only [Nat.sub_zero, List.take_length, List.length_append]
        exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
    have hAll := detBT_seq hPreD
      (detBT_seq hLoopD hPost12 (fun _ _ _ h => h) (fun _ _ _ => le_rfl)
        (fun _ _ _ _ => le_rfl))
      (fun c _ hc _ => by
        subst hc
        obtain ⟨hm1, hrN1, hrT1, hro1⟩ := serListPre_facts A.serStk c hc0.wrPre.one
          (by rw [hX0]; omega)
        refine ⟨le_rfl, by rw [hrN1, hX0, hlen0], fun _ => by rw [hrT1, hX0, Nat.sub_self]; rfl,
          by rw [hm1, Function.update_self, hc0.root],
          by rw [hro1 lenR (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide))
              (lenR_ne h13 (by decide)), hc0.wrPre.len]; simp [serEncPre],
          fun a ha => by rw [hm1, Function.update_of_ne (by omega)],
          fun a ha => by
            rw [hm1, Function.update_of_ne (by omega)]
            simp only [Nat.sub_self, List.take_zero, serEncPre, List.map_nil, List.flatten_nil,
              List.append_nil, writeWords]
            split_ifs with hlt
            · have hw := hc0.wrPre.words (a - c.data.regs rC) (by omega)
              rw [show c.data.regs rC + (a - c.data.regs rC) = a by omega] at hw
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
              exact hw
            · rfl,
          fun i _ i2 _ i4 i5 _ _ _ => hro1 i i4 i5 i2⟩)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    have htEq : 6 + (loopT (serListT (A.serTime enc []) l) l.length + (3 + 16)) =
        26 + (l.map fun a => A.serTime enc [] a + 32).sum := by
      rw [loopT_serListT]; omega
    refine ⟨_, hAll.mono (fun _ h => h) (fun c _ hc ⟨_, hInv0, _, hqF⟩ => ?_)
      (fun c _ hc => hc ▸ le_rfl) (le_of_eq htEq)⟩
    subst hc
    obtain ⟨_, _, _, hSavR, hLen, hLo, hHi, hReg⟩ := hInv0
    set cL := gLoop (execs (serListPre A.serStk) c)
    obtain ⟨hm, hrR, hro⟩ := serListPostR_facts A.serStk cL
    have hC := hReg rC (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (lenR_ne h13 (by decide)).symm
    have h1 := (hReg rONE (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hc0.wrPre.one
    have hZ := (hReg rZ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hc0.wrPre.zero
    have hWr := (hReg rWR (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hc0.wrPre.wr
    have hfull := congrArg List.length (serEncPre_full (A.encode enc) l)
    simp only [List.length_append, List.length_singleton] at hfull
    have hpreF : WrPre w lenR (acc ++ serEncPre (A.encode enc) l) 1 (execs (serListPostR A.serStk) cL) := by
      refine ⟨hc0.wrPre.wpos, (hro rONE (by decide) (by decide)).trans h1,
        (hro rZ (by decide) (by decide)).trans hZ,
        (hro rWR (by decide) (by decide)).trans hWr, ?_,
        by rw [hro lenR (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide)), hLen]; simp,
        by rw [(hro rC (by decide) (by decide)).trans hC, List.length_append]
           exact fits_mono hc0.wrPre.fit (by omega)⟩
      intro j hj'
      rw [(hro rC (by decide) (by decide)).trans hC, hm, hHi (c.data.regs rC + j) (by omega)]
      simpa using wordsAt_writeWords c.data.mem (c.data.regs rC)
        (packBits w (acc ++ serEncPre (A.encode enc) l)) j hj'
    have hwp := hqF _ hpreF
    have hCF : _ = c.data.regs rC := (hro rC (by decide) (by decide)).trans hC
    have hfullEq : acc ++ serEncPre (A.encode enc) l ++ [false] = acc ++ encList (A.encode enc) l := by
      rw [List.append_assoc, serEncPre_full]
    have hplen := packBits_length_mono (w := w)
      (a := acc ++ serEncPre (A.encode enc) l)
      (b := acc ++ encList (A.encode enc) l) hc0.wrPre.wpos (by rw [← hfullEq]; simp)
    refine ⟨by rw [hwp.1, hfullEq],
      fun a ha => by rw [hwp.2.1, writeWords_below _ _ _ (by rw [hCF]; omega), hm, hLo a ha],
      fun a ha => by
        rw [hwp.2.1, hCF, hfullEq]
        simp only [writeWords]
        split_ifs with h1'
        · rfl
        · rw [hm, hHi a ha]; simp only [Nat.sub_zero, List.take_length, writeWords]
          split_ifs with h2'
          · omega
          · rfl,
      fun i i1 i2 i3 i4 i5 i6 i7 => ?_⟩
    by_cases hRi : i = rR
    · subst hRi
      rw [hwp.2.2 rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (lenR_ne h13 (by decide)).symm, hrR, hC, hSavR, hc0.root]
    · rw [hwp.2.2 i i1 i2 i3 i4 i5 i6 i7, hro i i4 hRi, hReg i i1 i2 i3 i4 i5 i6 hRi i7]
  obtain ⟨_, hC⟩ := hCore
  exact ⟨_, (detBT_after_navSerS h13 hnav hC).mono (fun _ h => h)
    (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) (by simp only [WireSchema.serTime]; omega)⟩

private theorem serTagCons_detBT (h13 : 13 ≤ lenR.val) {tA tT : Ty S}
    (A : WireSchema S tA) (T : TagSchema S tT) (idx : Nat) (π : List Bool) (o hb H R : Nat)
    (v : tA.denote ⊕ tT.denote) (acc : List Bool)
    (hc : BlockAt p o (compileTagSerCode lenR (.cons A T) idx π o))
    (hIHA : ∀ a, v = .inl a →
      BlockAt p (o + (navCode π).length + 1 + T.serLen (idx + 1) (π ++ [true]) + 2 +
          12 * (BitCodec.encode idx).length)
        (compileSerCode lenR A (π ++ [true])
          (o + (navCode π).length + 1 + T.serLen (idx + 1) (π ++ [true]) + 2 +
            12 * (BitCodec.encode idx).length)) →
      ∃ g, DetBT (spec := spec) w M p
        (o + (navCode π).length + 1 + T.serLen (idx + 1) (π ++ [true]) + 2 +
          12 * (BitCodec.encode idx).length)
        (A.serLen (π ++ [true]))
        (NSerPreS w enc lenR A.serStk hb H R tA a (π ++ [true])
          (acc ++ BitCodec.encode idx) (A.encode enc a).length) g
        (WrPostS w lenR A.serStk (acc ++ BitCodec.encode idx) (A.encode enc a))
        (A.serTime enc (π ++ [true]) a)
        (fun c => c.data.regs rC +
          wordsFor w ((acc ++ BitCodec.encode idx).length + (A.encode enc a).length)))
    (hIHT : ∀ b, v = .inr b →
      BlockAt p (o + (navCode π).length + 1 + 1)
        (compileTagSerCode lenR T (idx + 1) (π ++ [true]) (o + (navCode π).length + 1 + 1)) →
      ∃ g, DetBT (spec := spec) w M p (o + (navCode π).length + 1 + 1)
        (T.serLen (idx + 1) (π ++ [true]))
        (NSerPreS w enc lenR T.serStk hb H R tT b (π ++ [true]) acc
          (BitCodec.encode (idx + 1 + T.idx b) ++ T.encodePay enc b).length) g
        (WrPostS w lenR T.serStk acc (BitCodec.encode (idx + 1 + T.idx b) ++ T.encodePay enc b))
        (T.serTime enc (idx + 1) (π ++ [true]) b)
        (fun c => c.data.regs rC +
          wordsFor w (acc.length + (BitCodec.encode (idx + 1 + T.idx b) ++ T.encodePay enc b).length))) :
    ∃ g, DetBT (spec := spec) w M p o ((TagSchema.cons A T).serLen idx π)
      (NSerPreS w enc lenR (max A.serStk T.serStk) hb H R (.sum tA tT) v π acc
        (BitCodec.encode (idx + (TagSchema.cons A T).idx v) ++
          (TagSchema.cons A T).encodePay enc v).length) g
      (WrPostS w lenR (max A.serStk T.serStk) acc
        (BitCodec.encode (idx + (TagSchema.cons A T).idx v) ++
          (TagSchema.cons A T).encodePay enc v))
      ((TagSchema.cons A T).serTime enc idx π v)
      (fun c => c.data.regs rC +
        wordsFor w (acc.length + (BitCodec.encode (idx + (TagSchema.cons A T).idx v) ++
          (TagSchema.cons A T).encodePay enc v).length)) := by
  set pre := (BitCodec.encode idx : List Bool)
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hc1, hite⟩ := blockAt_cons hrest
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  have hEl : (compileTagSerCode lenR T (idx + 1) (π ++ [true])
      (o + (navCode π).length + 1 + 1)).length = T.serLen (idx + 1) (π ++ [true]) :=
    compileTagSerCode_length lenR T (idx + 1) (π ++ [true]) _
  have hTl : (wrConstSeq lenR (BitCodec.encode idx) (o + (navCode π).length + 1 +
      T.serLen (idx + 1) (π ++ [true]) + 2) ++
      compileSerCode lenR A (π ++ [true]) (o + (navCode π).length + 1 +
      T.serLen (idx + 1) (π ++ [true]) + 2 + 12 * (BitCodec.encode idx).length)).length =
      12 * (BitCodec.encode idx).length + A.serLen (π ++ [true]) := by
    simp [wrConstSeq_length, compileSerCode_length]
  simp only [hEl, hTl] at hbr hj hT
  cases v with
  | inl a =>
      obtain ⟨hb1, hb2⟩ := blockAt_app hT (wrConstSeq_length lenR pre _)
      obtain ⟨_, h1⟩ := wrConstSeq_detBT (spec := spec) (w := w) (M := M) (p := p)
        lenR h13 pre acc _ hb1
      obtain ⟨_, hA⟩ := hIHA a rfl hb2
      obtain ⟨_, h12⟩ := serPrefix_detBT h13 (tA := .sum tA tT) (vA := .inl a) (πA := π)
        (le_max_left A.serStk T.serStk) h1 hA
        (fun _ hc' => by
          obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr
          exact ⟨navIn_append _ _ _ _ true hc'.navIn (by simp; omega),
            by simpa [navFrom_append, navFrom] using hr⟩)
      have hI := (detBT_ite_true (.eq rT rZ)
        (Pre := fun c => NSerPreS w enc lenR (max A.serStk T.serStk) hb H R (.sum tA tT) (.inl a)
          π acc (pre ++ A.encode enc a).length c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        hbr hj h12
        (fun _ _ ⟨hc', hT0⟩ => by
          have htag : _ = 0 := hc'.repr.2.2.2.1
          simp [condHolds, hT0, htag, hc'.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _)
        (fun _ _ _ => le_rfl)).mono (t' := 16 * pre.length + A.serTime enc (π ++ [true]) a + 2)
        (fun _ h => h) (fun _ _ _ hq => wrPostS_data (goto_data _ _).symm rfl hq)
        (fun _ _ _ => le_rfl) le_rfl
      obtain ⟨g, hg⟩ := serLoadTag_detBT h13 hnav hc1 hI
      have hg' := hg.mono (t' := (TagSchema.cons A T).serTime enc idx π (.inl a))
        (fun _ h => h) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl)
        (by simp [TagSchema.serTime, pre]; omega)
      exact ⟨g, by simpa only [TagSchema.idx, TagSchema.encodePay, TagSchema.serLen, Nat.add_zero] using hg'⟩
  | inr b =>
      obtain ⟨_, hB⟩ := hIHT b rfl hE
      have hidx : idx + (T.idx b + 1) = idx + 1 + T.idx b := by omega
      have hB' := hB.mono
        (Pre' := NSerPreS w enc lenR (max A.serStk T.serStk) hb H R (.sum tA tT) (.inr b) π acc
          (BitCodec.encode (idx + 1 + T.idx b) ++ T.encodePay enc b).length)
        (Q' := WrPostS w lenR (max A.serStk T.serStk) acc
          (BitCodec.encode (idx + 1 + T.idx b) ++ T.encodePay enc b))
        (B' := fun c => c.data.regs rC +
          wordsFor w (acc.length + (BitCodec.encode (idx + 1 + T.idx b) ++ T.encodePay enc b).length))
        (fun _ hc' => by
          obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr
          exact ⟨hc'.wrPre, hc'.root, by have := hc'.hpLeC; omega,
            navIn_append _ _ _ _ true hc'.navIn (by simp; omega),
            by simpa [navFrom_append, navFrom] using hr⟩)
        (fun _ _ _ hq => hq.mono_stk (le_max_right _ _))
        (fun _ _ _ => le_rfl) le_rfl
      have hI := (detBT_ite_false (.eq rT rZ)
        (Pre := fun c => NSerPreS w enc lenR (max A.serStk T.serStk) hb H R (.sum tA tT) (.inr b)
          π acc (BitCodec.encode (idx + 1 + T.idx b) ++ T.encodePay enc b).length c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        hbr hj hB'
        (fun _ _ ⟨hc', hT0⟩ => by
          have htag : _ = 1 := hc'.repr.2.2.2.1
          simp [condHolds, hT0, htag, hc'.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _)
        (fun _ _ _ => le_rfl)).mono
        (fun _ h => h)
        (fun _ _ _ hq => wrPostS_data (goto_data _ _).symm (goto_data _ _) hq)
        (fun _ _ _ => le_rfl) le_rfl
      obtain ⟨g, hg⟩ := serLoadTag_detBT h13 hnav hc1 hI
      have hg' := hg.mono (t' := (TagSchema.cons A T).serTime enc idx π (.inr b))
        (fun _ h => h) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl)
        (by simp [TagSchema.serTime]; omega)
      exact ⟨g, by simpa only [TagSchema.idx, TagSchema.encodePay, TagSchema.serLen, hidx] using hg'⟩

/-! ### 1.3 ONE Mutual Structural Soundness Theorem for ALL 11 Serializer Constructors -/

mutual

/-- **Unified structural serializer soundness (ALL 11 constructors of `WireSchema`)**:
proves exact bit output `s.encode enc v`, step bound `s.serTime enc π v`, stack-buffered memory
discipline `WrPostS`, and `TouchedBelow (rC + wordsFor w (|acc| + |encode v|))` in ONE mutual
induction. -/
theorem compileSerCode_detBT (h13 : 13 ≤ lenR.val) :
    ∀ {t : Ty S} (s : WireSchema S t) (π : List Bool) (o hb H R : Nat)
      (v : t.denote) (acc : List Bool),
      s.WF w → s.Valid enc v →
      BlockAt p o (compileSerCode lenR s π o) →
      ∃ g, DetBT (spec := spec) w M p o (s.serLen π)
        (NSerPreS w enc lenR s.serStk hb H R t v π acc (s.encode enc v).length) g
        (WrPostS w lenR s.serStk acc (s.encode enc v)) (s.serTime enc π v)
        (fun c => c.data.regs rC + wordsFor w (acc.length + (s.encode enc v).length))
  | _, .unit, π, o, hb, H, R, _, acc, _, _, _ => by
      have h0 := detBT_straight (spec := spec) (w := w) (M := M) (p := p) [] o
        (fun _ hi => by simp at hi)
        (NSerPreS w enc lenR 0 hb H R .unit () π acc 0)
        (fun c => c.data.regs rC + wordsFor w (acc.length + 0))
        (fun _ _ => trivial) (fun _ _ _ => trivial)
      exact ⟨_, h0.mono (fun _ h => h) (fun c _ hc _ => wrPost_toWrPostS 0 (wrPost_nil c hc.wrPre))
        (fun _ _ _ => le_rfl) le_rfl⟩
  | _, .bool, π, o, hb, H, R, v, acc, _, _, hc => by
      obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
      obtain ⟨hc1, hc2⟩ := blockAt_app (b₁ := [RAMInstr.copy rT rX]) hrest rfl
      rw [List.length_singleton] at hc2
      have hA := detBT_straight (spec := spec) (w := w) (M := M) (p := p)
        [RAMInstr.copy rT rX] (o + (navCode π).length) hc1
        (fun c => NSerPreS w enc lenR 0 hb H R .bool v π acc 1 c ∧
          c.data.regs rX = navFrom c.data.mem R π)
        (fun c => c.data.regs rC + wordsFor w (acc.length + 1))
        (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ => ⟨trivial, trivial⟩)
      obtain ⟨_, hB⟩ := wrBit_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 _ hc2
      have hB' := hB.len_eq (l' := 11) (by simp [putBit_length])
      have hset : ∀ c, NSerPreS w enc lenR 0 hb H R .bool v π acc 1 c →
          c.data.regs rX = navFrom c.data.mem R π →
          WrInv w lenR c.data.mem c.data.regs acc [] 1 (execs [RAMInstr.copy rT rX] c) ∧
          (execs [RAMInstr.copy rT rX] c).data.regs rT = if v then 1 else 0 := fun c hc' hX => by
        have hrep : navFrom c.data.mem R π = if v then 1 else 0 := hc'.repr
        exact ⟨(wrInv_init hc'.wrPre).set h13 rT (Or.inr (Or.inl rfl)) _ rfl,
          by simp [exec, hX, hrep]⟩
      have hAB := (detBT_seq hA hB'
        (fun c _ ⟨hc', hX⟩ _ => ⟨c.data.mem, c.data.regs, acc, [], 0, v, hset c hc' hX⟩)
        (fun _ _ _ => le_rfl)
        (fun c _ ⟨hc', _⟩ _ => by
          have hne : lenR ≠ rT := lenR_ne h13 (by decide)
          simp [exec, hne, hc'.wrPre.len])).len_eq (l' := 12) (by decide)
      have hAB' := hAB.mono (t' := 12) (fun _ h => h) (fun c _ ⟨hc', hX⟩ ⟨_, hq2⟩ =>
        wrPost_toWrPostS 0 (wrPost_of_inv (hq2 c.data.mem c.data.regs acc [] 0 v
          (hset c hc' hX).1 (hset c hc' hX).2).1))
        (fun _ _ _ => le_rfl) (by decide)
      exact ⟨_, detBT_after_navSerS h13 hnav hAB'⟩
  | _, .nat, π, o, hb, H, R, v, acc, _, _, hc => by
      obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
      obtain ⟨hc1, hc2⟩ := blockAt_app (b₁ := [RAMInstr.copy rN rX]) hrest rfl
      rw [List.length_singleton] at hc2
      obtain ⟨_, hB⟩ := detBT_param (spec := spec) (w := w) (M := M) (p := p)
        (o := o + (navCode π).length + 1) (len := 51)
        (t := 32 * (BitCodec.encode (v : Nat)).length + 40)
        (fun d => Fits w (v : Nat) ∧ WrPre w lenR acc (BitCodec.encode (v : Nat)).length d ∧
          d.data.regs rN = v)
        (fun _ => ()) (fun _ d => Fits w (v : Nat) ∧
          WrPre w lenR acc (BitCodec.encode (v : Nat)).length d ∧ d.data.regs rN = v)
        (WrPost w lenR acc (BitCodec.encode (v : Nat)))
        (fun c => c.data.regs rC + wordsFor w (acc.length + (BitCodec.encode (v : Nat)).length))
        (fun _ h => h) fun _ => by
          by_cases hfv : Fits w (v : Nat)
          · obtain ⟨g, hg⟩ := wrNat_detBT (spec := spec) (w := w) (M := M) (p := p)
              lenR v acc _ h13 hfv hc2
            exact ⟨g, hg.mono (fun _ h => h.2) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl⟩
          · exact ⟨id, (detBT_vac _ 51 _ id (fun _ _ => False) _).mono
              (fun _ h => absurd h.1 hfv) (fun _ _ h _ => absurd h.1 hfv)
              (fun _ _ _ => le_rfl) le_rfl⟩
      exact nserS_copyN_detBT h13 π hnav hc1 hB fun c hc' hX =>
        ⟨hc'.repr.2, wrPre_copy_rN_S h13 hc'.wrPre, by simp [exec, hX, hc'.repr.1]⟩
  | _, .fixed k, π, o, hb, H, R, v, acc, hW, hV, hc => by
      obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
      obtain ⟨hc1, hc2⟩ := blockAt_app (b₁ := [RAMInstr.copy rN rX]) hrest rfl
      rw [List.length_singleton] at hc2
      obtain ⟨gB, hB⟩ := wrFix_detBT (spec := spec) (w := w) (M := M) (p := p)
        lenR k v acc _ h13 hW hV hc2
      have hB' : DetBT (spec := spec) w M p (o + (navCode π).length + 1) 17
          (fun d => WrPre w lenR acc (fixBits k v).length d ∧ d.data.regs rN = v) gB
          (WrPost w lenR acc (fixBits k v)) (24 * k + 8)
          (fun c => c.data.regs rC + wordsFor w (acc.length + (fixBits k v).length)) := by
        simpa [fixBits_length] using hB
      exact nserS_copyN_detBT h13 π hnav hc1 hB' fun c hc' hX =>
        ⟨wrPre_copy_rN_S h13 hc'.wrPre, by simp [exec, hX, hc'.repr.1]⟩
  | _, .bytes b, π, o, hb, H, R, v, acc, _, _, hc =>
      serBase_detBT h13 b π o hb H R v acc hc
  | _, .blob b _, π, o, hb, H, R, v, acc, _, _, hc =>
      serBase_detBT h13 b π o hb H R v acc hc
  | _, .prod A B, π, o, hb, H, R, v, acc, hW, hV, hc => by
      obtain ⟨hb1, hb2⟩ := blockAt_app hc (compileSerCode_length lenR A (π ++ [false]) o)
      obtain ⟨_, hA⟩ := compileSerCode_detBT h13 A (π ++ [false]) o hb H R v.1 acc hW.1 hV.1 hb1
      obtain ⟨_, hB⟩ := compileSerCode_detBT h13 B (π ++ [true]) (o + A.serLen (π ++ [false]))
        hb H R v.2 (acc ++ A.encode enc v.1) hW.2 hV.2 hb2
      exact serProd_detBT h13 A B π o hb H R v acc hA hB
  | _, .opt A, π, o, hb, H, R, v, acc, hW, hV, hc =>
      serOpt_detBT h13 A π o hb H R v acc hc fun a hv hb2 =>
        compileSerCode_detBT h13 A (π ++ [false]) _ hb H R a (acc ++ [true]) hW (by subst hv; exact hV) hb2
  | _, .sum A B, π, o, hb, H, R, v, acc, hW, hV, hc =>
      serSum_detBT h13 A B π o hb H R v acc hc
        (fun a hv hb2 => compileSerCode_detBT h13 A (π ++ [true]) _ hb H R a (acc ++ [false])
          hW.1 (by subst hv; exact hV) hb2)
        (fun b hv hb2 => compileSerCode_detBT h13 B (π ++ [true]) _ hb H R b (acc ++ [true])
          hW.2 (by subst hv; exact hV) hb2)
  | _, .list A, π, o, hb, H, R, l, acc, hW, hV, hc =>
      serList_detBT h13 A π o hb H R l acc hV hc fun elem o' R' acc' hElemV hbE =>
        compileSerCode_detBT h13 A [] o' hb H R' elem acc' hW hElemV hbE
  | _, .tagged T, π, o, hb, H, R, v, acc, hW, hV, hc => by
      obtain ⟨g, hg⟩ := compileTagSerCode_detBT h13 T 0 π o hb H R v acc hW.2 hV hc
      rw [Nat.zero_add] at hg
      exact ⟨g, hg⟩

/-- Unified structural serializer soundness for `TagSchema` (ALL multi-constructor tagged sums). -/
theorem compileTagSerCode_detBT (h13 : 13 ≤ lenR.val) :
    ∀ {t : Ty S} (T : TagSchema S t) (idx : Nat) (π : List Bool) (o hb H R : Nat)
      (v : t.denote) (acc : List Bool),
      T.WF w → T.Valid enc v →
      BlockAt p o (compileTagSerCode lenR T idx π o) →
      ∃ g, DetBT (spec := spec) w M p o (T.serLen idx π)
        (NSerPreS w enc lenR T.serStk hb H R t v π acc
          (BitCodec.encode (idx + T.idx v) ++ T.encodePay enc v).length) g
        (WrPostS w lenR T.serStk acc (BitCodec.encode (idx + T.idx v) ++ T.encodePay enc v))
        (T.serTime enc idx π v)
        (fun c => c.data.regs rC +
          wordsFor w (acc.length + (BitCodec.encode (idx + T.idx v) ++ T.encodePay enc v).length))
  | _, .one A, idx, π, o, hb, H, R, v, acc, hW, hV, hc => by
      set pre := (BitCodec.encode idx : List Bool)
      obtain ⟨hb1, hb2⟩ := blockAt_app hc (wrConstSeq_length lenR pre o)
      obtain ⟨_, h1⟩ := wrConstSeq_detBT (spec := spec) (w := w) (M := M) (p := p)
        lenR h13 pre acc o hb1
      obtain ⟨_, hA⟩ := compileSerCode_detBT h13 A π (o + 12 * pre.length) hb H R v
        (acc ++ pre) hW hV hb2
      obtain ⟨g, hg⟩ := serPrefix_detBT h13 (tA := _) (vA := v) (πA := π) le_rfl h1 hA
        (fun _ hc' => ⟨hc'.navIn, hc'.repr⟩)
      exact ⟨g, by simpa only [TagSchema.idx, TagSchema.encodePay, TagSchema.serLen,
        TagSchema.serStk, TagSchema.serTime, Nat.add_zero] using hg⟩
  | _, .cons A T, idx, π, o, hb, H, R, v, acc, hW, hV, hc =>
      serTagCons_detBT h13 A T idx π o hb H R v acc hc
        (fun a hv hb2 => compileSerCode_detBT h13 A (π ++ [true]) _ hb H R a
          (acc ++ BitCodec.encode idx) hW.1 (by subst hv; exact hV) hb2)
        (fun b hv hE => compileTagSerCode_detBT h13 T (idx + 1) (π ++ [true]) _ hb H R b acc
          hW.2 (by subst hv; exact hV) hE)

end

/-- Direct canonical `Touched.Basic.BlockTouched` theorem for `compileSerCode` across all 11
`WireSchema` constructors. -/
theorem compileSerCode_blockTouched (h13 : 13 ≤ lenR.val) {t : Ty S} (s : WireSchema S t)
    (π : List Bool) (o hb H R : Nat) (v : t.denote) (acc : List Bool)
    (hW : s.WF w) (hV : s.Valid enc v) (hc : BlockAt p o (compileSerCode lenR s π o)) :
    BlockTouched (spec := spec) w M p o (s.serLen π)
      (NSerPreS w enc lenR s.serStk hb H R t v π acc (s.encode enc v).length)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (s.encode enc v).length)) :=
  (compileSerCode_detBT (spec := spec) h13 s π o hb H R v acc hW hV hc).choose_spec.toBlockTouched

/-! ### 1.4 Block-level & Phase-level Serializer Contracts (`SerFSOKT`, `NSerIT`, `SerFOKT`,
`SerOKT`, `SerPhaseOKT`) & Soundness Theorems -/

private theorem allNoMem_nwSerPre (w : Nat) (src lenR : Fin numRegs) :
    allNoMem (nwSerPre w src lenR) = true := rfl

private theorem allNoMem_nwSerPost (lenR : Fin numRegs) :
    allNoMem (nwSerPost lenR) = true := rfl

private theorem allNoMem_phaseSerPrologue (off : Nat) :
    allNoMem (phaseSerPrologue off) = true := rfl

private theorem phaseSerPrologue_exec (off : Nat) (c : RAMCfg numRegs) :
    (execs (phaseSerPrologue off) c).data.regs regOut = c.data.regs regHp + off ∧
    (execs (phaseSerPrologue off) c).data.regs regC = c.data.regs regHp + off ∧
    (execs (phaseSerPrologue off) c).data.regs regHp = c.data.regs regHp ∧
    (execs (phaseSerPrologue off) c).data.regs regFp = c.data.regs regFp ∧
    (execs (phaseSerPrologue off) c).data.regs regSt = c.data.regs regSt ∧
    (execs (phaseSerPrologue off) c).data.regs regX = c.data.regs regX ∧
    (execs (phaseSerPrologue off) c).data.mem = c.data.mem := by
  simp +decide [phaseSerPrologue, exec, RAMData.set, Function.update, RAMBinOp.eval,
    regOut, regC, regHp, regFp, regSt, regX, rD]

private theorem phaseSerPrologue_safe (w off : Nat) (c : RAMCfg numRegs)
    (h1 : Fits w off) (h2 : Fits w (c.data.regs regHp + off)) :
    SafeAll w (phaseSerPrologue off) c := by
  simp +decide [phaseSerPrologue, SafeAll, Safe, exec, RAMData.set, Function.update,
    RAMBinOp.eval, regOut, regC, regHp, rD]
  exact ⟨h1, h2⟩

private theorem mem_eq_writeWords_self {mem : Nat → Nat} {a : Nat} {ws : List Nat}
    (h : SpecG.WordsAt mem a ws) : mem = writeWords mem a ws := by
  funext x
  simp only [writeWords]
  split_ifs with hx
  · have hk : x - a < ws.length := by omega
    have h1 := h (x - a) hk
    rw [show a + (x - a) = x by omega] at h1
    rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  · rfl

private theorem serKeepN_regFp_regLen : SerKeepN regLen regFp :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem serKeepN_regOut_regLen : SerKeepN regLen regOut :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem serKeepN_regSt_regLen : SerKeepN regLen regSt :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Stack-buffered entry precondition for `compileSerBlock`, parameterized by explicit heap
ceiling `H : Nat` (matching `CompQuerySer.SerFSPre`; reduces to `Codec.SerFPre` at `stk = 0`
and `H = c.data.regs regHp`). -/
@[expose] def SerFSPre (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (stk hb H : Nat) (src dst : Fin numRegs) (tS : Nat) (t : Ty S) (v : t.denote)
    (c : RAMCfg numRegs) : Prop :=
  Repr w enc hb H c.data.mem t v (c.data.regs src) ∧
  H + stk ≤ c.data.regs dst ∧
  Fits w (c.data.regs dst + tS)

/-- Stack-buffered exit postcondition for `compileSerBlock`: guarantees `WordsAt` at `dst`,
preserves every address `a` with `a + stk < c.data.regs dst`, matches `writeWords` at `≥ dst`
(hence reduces to `Codec.SerFPost` at `stk = 0`), advances `dst` by `ws.length`, and preserves
`regHp`, `queries`, and `Keep` registers. -/
@[expose] def SerFSPost (stk : Nat) (dst lenR : Fin numRegs) (Keep : Fin numRegs → Prop)
    (tS : Nat) {t : Ty S} (Out : Nat → List Nat → t.denote → Prop) (v : t.denote)
    (c c' : RAMCfg numRegs) : Prop :=
  ∃ ws, Out (c'.data.regs lenR) ws v ∧ ws.length ≤ tS ∧
    SpecG.WordsAt c'.data.mem (c.data.regs dst) ws ∧
    (∀ a, a + stk < c.data.regs dst → c'.data.mem a = c.data.mem a) ∧
    (∀ a, c.data.regs dst ≤ a → c'.data.mem a = writeWords c.data.mem (c.data.regs dst) ws a) ∧
    c'.data.regs dst = c.data.regs dst + ws.length ∧
    c'.data.regs regHp = c.data.regs regHp ∧
    c'.queries = c.queries ∧
    ∀ i, Keep i → c'.data.regs i = c.data.regs i

/-- Stack-buffered serializer block contract parameterized by explicit heap ceiling `H`
(supports arbitrary nested `.list`, `.fixed`, `.tagged`; aligns with `CompQuerySer.SerFSOK`). -/
@[expose] def SerFSOK (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len stk hb H : Nat) (src dst lenR : Fin numRegs)
    (Keep : Fin numRegs → Prop) (t : Ty S) (P : t.denote → Prop) (tS : t.denote → Nat)
    (Out : Nat → List Nat → t.denote → Prop) : Prop :=
  ∀ v, P v → ∃ g : RAMCfg numRegs → RAMCfg numRegs, BlockSpec (spec := spec) w M p o len
    (SerFSPre w enc stk hb H src dst (tS v) t v)
    (SerFSPost stk dst lenR Keep (tS v) Out v) (tS v) (fun c => pure (some (g c)))

/-- Touched-aware stack-buffered serializer block contract (`SerFSOK` + canonical
`Touched.Basic.BlockExitsTouched`, implying `Touched.Basic.BlockTouched`). -/
@[expose] def SerFSOKT (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len stk hb H : Nat) (src dst lenR : Fin numRegs)
    (Keep : Fin numRegs → Prop) (t : Ty S) (P : t.denote → Prop) (tS : t.denote → Nat)
    (Out : Nat → List Nat → t.denote → Prop) : Prop :=
  SerFSOK (spec := spec) w M enc p o len stk hb H src dst lenR Keep t P tS Out ∧
  ∀ v, P v → BlockExitsTouched (spec := spec) w M p o len
    (SerFSPre w enc stk hb H src dst (tS v) t v) (fun c => c.data.regs dst + tS v)

theorem SerFSOKT.blockTouched {o len stk hb H : Nat} {src dst lenR : Fin numRegs}
    {Keep : Fin numRegs → Prop} {t : Ty S} {P : t.denote → Prop} {tS : t.denote → Nat}
    {Out : Nat → List Nat → t.denote → Prop}
    (h : SerFSOKT (spec := spec) w M enc p o len stk hb H src dst lenR Keep t P tS Out)
    (v : t.denote) (hV : P v) :
    BlockTouched (spec := spec) w M p o len
      (SerFSPre w enc stk hb H src dst (tS v) t v) (fun c => c.data.regs dst + tS v) :=
  (h.2 v hV).toBlockTouched

/-- Touched-aware zero-stack serializer node (bridges directly to `Touched.Native.NSerIT`). -/
structure NSerIT (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (lenR : Fin numRegs) (t : Ty S) (π : List Bool) where
  base : NSerI w enc lenR t π
  touched : ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : t.denote) (acc : List Bool), BlockAt p o (base.code o) →
    BlockExitsTouched (spec := spec) w M p o base.len
      (NSerPre w enc lenR hb H R t v π acc (base.bits v).length)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (base.bits v).length))

theorem NSerIT.blockTouched {t : Ty S} {π : List Bool} (S0 : NSerIT w enc lenR t π)
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb H R : Nat) (v : t.denote) (acc : List Bool)
    (hc : BlockAt p o (S0.base.code o)) :
    BlockTouched (spec := spec) w M p o S0.base.len
      (NSerPre w enc lenR hb H R t v π acc (S0.base.bits v).length)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (S0.base.bits v).length)) :=
  (S0.touched (spec := spec) M p o hb H R v acc hc).toBlockTouched

/-- Touched-aware `Codec.SerFOK` contract (`SerFOK` + canonical `BlockExitsTouched`, bridging
directly to `Touched.MacroWord.SerFOKT`). -/
@[expose] def SerFOKT (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len hb : Nat) (src dst lenR : Fin numRegs)
    (Keep : Fin numRegs → Prop) (t : Ty S) (tS : t.denote → Nat)
    (Out : Nat → List Nat → t.denote → Prop) : Prop :=
  SerFOK (spec := spec) w M enc p o len hb src dst lenR Keep t tS Out ∧
  ∀ v, BlockExitsTouched (spec := spec) w M p o len
    (SerFPre w enc hb src dst (tS v) t v) (fun c => c.data.regs dst + tS v)

theorem SerFOKT.blockTouched {o len hb : Nat} {src dst lenR : Fin numRegs}
    {Keep : Fin numRegs → Prop} {t : Ty S} {tS : t.denote → Nat}
    {Out : Nat → List Nat → t.denote → Prop}
    (h : SerFOKT (spec := spec) w M enc p o len hb src dst lenR Keep t tS Out) (v : t.denote) :
    BlockTouched (spec := spec) w M p o len
      (SerFPre w enc hb src dst (tS v) t v) (fun c => c.data.regs dst + tS v) :=
  (h.2 v).toBlockTouched

/-- Touched-aware `Phase.SerOK` contract (`Phase.SerOK` + canonical `BlockExitsTouched`, bridging
directly to `Touched.MacroWord.SerOKT` and `SerOKPT`). -/
@[expose] def SerOKT (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len HB Hmax tS : Nat) (t : Ty S)
    (Out : List Bool → t.denote → Prop) : Prop :=
  SerOK (spec := spec) w M enc p o len HB Hmax tS t Out ∧
  ∀ v : t.denote, BlockExitsTouched (spec := spec) w M p o len
    (SerPre w enc HB Hmax tS t v) (fun c => c.data.regs regHp + tS)

theorem SerOKT.blockTouched {o len HB Hmax tS : Nat} {t : Ty S}
    {Out : List Bool → t.denote → Prop}
    (h : SerOKT (spec := spec) w M enc p o len HB Hmax tS t Out) (v : t.denote) :
    BlockTouched (spec := spec) w M p o len
      (SerPre w enc HB Hmax tS t v) (fun c => c.data.regs regHp + tS) :=
  (h.2 v).toBlockTouched

/-- Phase-level exact-bit serializer entry precondition (handles BOTH `s.serStk = 0` AND
stack-buffered `s.serStk > 0` with `extra` post-body root words above `regHp`; matches
`CompGameDesSer.NatSerHaltPreS` verbatim). -/
@[expose] def SerPhasePre (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (extra HB Hmax tS : Nat) (t : Ty S) (v : t.denote) (c : RAMCfg numRegs) : Prop :=
  Repr w enc HB (c.data.regs regHp + extra) c.data.mem t v (c.data.regs regX) ∧
  HB ≤ c.data.regs regHp ∧ c.data.regs regHp ≤ Hmax ∧ Fits w (Hmax + tS)

/-- Phase-level exact-bit serialize-and-halt contract (`Phase.SerHaltPost` for both `serStk = 0`
and `serStk > 0`, matching `CompGameDesSer.natSerHaltS_spec` / `SpkExtCode.SerNatOKP`). -/
@[expose] def SerPhaseOK (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len extra HB Hmax tS : Nat) (t : Ty S)
    (P : t.denote → Prop) (Out : List Bool → t.denote → Prop) : Prop :=
  ∀ v : t.denote, P v → ∃ g : RAMCfg numRegs → RAMCfg numRegs,
    BlockSpec (spec := spec) w M p o len (SerPhasePre w enc extra HB Hmax tS t v)
      (SerHaltPost w tS Out v) (3 + tS) (fun c => pure (some (g c)))

/-- Touched-aware phase-level exact-bit serializer contract (`SerPhaseOK` + canonical
`BlockExitsTouched`, implying `BlockTouched`). -/
@[expose] def SerPhaseOKT (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len extra HB Hmax tS : Nat) (t : Ty S)
    (P : t.denote → Prop) (Out : List Bool → t.denote → Prop) : Prop :=
  SerPhaseOK (spec := spec) w M enc p o len extra HB Hmax tS t P Out ∧
  ∀ v : t.denote, P v → BlockExitsTouched (spec := spec) w M p o len
    (SerPhasePre w enc extra HB Hmax tS t v) (fun c => c.data.regs regHp + tS)

theorem SerPhaseOKT.blockTouched {o len extra HB Hmax tS : Nat} {t : Ty S}
    {P : t.denote → Prop} {Out : List Bool → t.denote → Prop}
    (h : SerPhaseOKT (spec := spec) w M enc p o len extra HB Hmax tS t P Out)
    (v : t.denote) (hV : P v) :
    BlockTouched (spec := spec) w M p o len
      (SerPhasePre w enc extra HB Hmax tS t v) (fun c => c.data.regs regHp + tS) :=
  (h.2 v hV).toBlockTouched

theorem serFSPre_zero_iff (hb : Nat) (src dst : Fin numRegs) (tS : Nat) (t : Ty S) (v : t.denote)
    (c : RAMCfg numRegs) :
    SerFSPre w enc 0 hb (c.data.regs regHp) src dst tS t v c ↔
      SerFPre w enc hb src dst tS t v c := by
  simp [SerFSPre, SerFPre]

theorem serFSPost_zero_iff (dst lenR : Fin numRegs) (Keep : Fin numRegs → Prop) {t : Ty S}
    (tS : Nat) (Out : Nat → List Nat → t.denote → Prop) (v : t.denote) (c c' : RAMCfg numRegs) :
    SerFSPost 0 dst lenR Keep tS Out v c c' ↔
      SerFPost dst lenR Keep tS Out v c c' := by
  constructor
  · rintro ⟨ws, h1, h2, _, hlo, hhi, h5, h6, h7, h8⟩
    refine ⟨ws, h1, h2, funext fun a => ?_, h5, h6, h7, h8⟩
    by_cases ha : a < c.data.regs dst
    · rw [hlo a (by omega), writeWords_below _ _ _ ha]
    · exact hhi a (by omega)
  · rintro ⟨ws, h1, h2, hm, h5, h6, h7, h8⟩
    exact ⟨ws, h1, h2, by rw [hm]; exact wordsAt_writeWords _ _ _,
      fun a ha => by rw [hm]; exact writeWords_below _ _ _ (by omega),
      fun a _ => by rw [hm], h5, h6, h7, h8⟩

/-- Core `DetBT` block theorem for `compileSerBlock` parameterized by explicit heap ceiling `H`. -/
theorem compileSerBlock_detBT (hw : 0 < w) (h13 : 13 ≤ lenR.val) {t : Ty S}
    (s : WireSchema S t) (hW : s.WF w) (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H : Nat) (src : Fin numRegs) {Keep : Fin numRegs → Prop}
    (hKeep : ∀ i, Keep i → SerKeepN lenR i)
    (hc : BlockAt p o (compileSerBlock w src lenR s o)) (v : t.denote) (hV : s.Valid enc v) :
    ∃ g, DetBT (spec := spec) w M p o s.serBlockLen
      (SerFSPre w enc s.serStk hb H src regC (s.serTD (s.encode enc v).length) t v) g
      (SerFSPost s.serStk regC lenR Keep (s.serTD (s.encode enc v).length)
        (fun n ws v => ws = packBits w (s.encode enc v) ∧ n = (s.encode enc v).length) v)
      (s.serTD (s.encode enc v).length)
      (fun c => c.data.regs regC + s.serTD (s.encode enc v).length) := by
  obtain ⟨hbP, hrest⟩ := blockAt_app hc (nwSerPre_length w src lenR)
  obtain ⟨hbS, hbE⟩ := blockAt_app hrest (compileSerCode_length lenR s [] (o + 5))
  rw [show o + 5 + s.serLen [] = o + (5 + s.serLen []) by omega] at hbE
  have hNQ := noQ_of_block hc (qfree_compileSerBlock w src lenR s o)
  rw [compileSerBlock_length] at hNQ
  set tSv := s.serTD (s.encode enc v).length
  have hbt := s.encode_length_le_serTime enc [] v
  have htle : 5 + s.serTime enc [] v + 5 ≤ tSv := by
    have := s.serTime_le enc [] v
    simp only [tSv, WireSchema.serTD]; omega
  have hP := detBT_straight (spec := spec) (w := w) (M := M) (p := p) (nwSerPre w src lenR) o hbP
    (SerFSPre w enc s.serStk hb H src regC tSv t v) (fun c => c.data.regs regC + tSv)
    (fun c _ => nwSerPre_safe hw src lenR c)
    (fun _ _ _ => instrsTouchedBelow_of_noMem _ _ (allNoMem_nwSerPre w src lenR) _)
  obtain ⟨gMid, hMid⟩ := detBT_param (spec := spec) (w := w) (M := M) (p := p)
    (o := o + 5) (len := s.serLen []) (t := s.serTime enc [] v)
    (fun d => NSerPreS w enc lenR s.serStk hb H (d.data.regs rR) t v [] []
      (s.encode enc v).length d)
    (fun d => d.data.regs rR)
    (fun R' d => NSerPreS w enc lenR s.serStk hb H R' t v [] []
      (s.encode enc v).length d ∧ d.data.regs rR = R')
    (WrPostS w lenR s.serStk [] (s.encode enc v))
    (fun c => c.data.regs rC + wordsFor w (0 + (s.encode enc v).length))
    (fun _ h => ⟨h, rfl⟩)
    (fun R' => by
      obtain ⟨g, hg⟩ := compileSerCode_detBT (spec := spec) (w := w) (M := M) (p := p)
        (enc := enc) h13 s [] (o + 5) hb H R' v [] hW hV hbS
      exact ⟨g, hg.mono (fun _ h => h.1) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl⟩)
  have h1 := detBT_seq hP hMid
    (fun c _ hpre _ => by
      obtain ⟨m1, rR1, rONE1, rZ1, rWR1, rL1, ro1⟩ := nwSerPre_facts w src lenR h13 c
      have rC1 : (execs (nwSerPre w src lenR) c).data.regs rC = c.data.regs regC :=
        ro1 rC (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
      have hW0 : SpecG.WordsAt (execs (nwSerPre w src lenR) c).data.mem
          ((execs (nwSerPre w src lenR) c).data.regs rC) (packBits w []) := by
        intro _ hk
        have h0 : wordsFor w 0 = 0 := by
          simp [wordsFor, show w ≠ 0 by omega, Nat.div_eq_of_lt (show w - 1 < w by omega)]
        have hk' : _ < wordsFor w ([] : List Bool).length := packBits_length hw [] ▸ hk
        simp [h0] at hk'
      refine ⟨⟨hw, rONE1, rZ1, rWR1, hW0, rL1, ?_⟩, rfl, ?_, trivial, ?_⟩
      · rw [rC1]; exact fits_mono hpre.2.2 (by simp; omega)
      · rw [rC1]; exact hpre.2.1
      · rw [m1, rR1]; exact hpre.1)
    (fun _ _ _ => le_rfl)
    (fun c _ _ _ => by
      obtain ⟨_, _, _, _, _, _, ro1⟩ := nwSerPre_facts w src lenR h13 c
      have rC1 : (execs (nwSerPre w src lenR) c).data.regs rC = c.data.regs regC :=
        ro1 rC (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
      have hwf := wordsFor_le_self w (s.encode enc v).length
      rw [rC1, Nat.zero_add]; omega)
  have hE := detBT_straight (spec := spec) (w := w) (M := M) (p := p) (nwSerPost lenR) _ hbE
    (fun e => e.data.regs rWR = w ∧ Fits w (e.data.regs rC + e.data.regs lenR))
    (fun _ => 0)
    (fun e ⟨hwr, hfit⟩ => nwSerPost_safe hw lenR h13 e hwr hfit)
    (fun _ _ _ => instrsTouchedBelow_of_noMem _ _ (allNoMem_nwSerPost lenR) _)
  have h2 := detBT_seq h1 hE
    (fun c _ hpre ⟨_, hq1⟩ => by
      obtain ⟨_, _, _, _, rWR1, _, ro1⟩ := nwSerPre_facts w src lenR h13 c
      have rC1 : (execs (nwSerPre w src lenR) c).data.regs rC = c.data.regs regC :=
        ro1 rC (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
      have rWR2 : (gMid (execs (nwSerPre w src lenR) c)).data.regs rWR = w := by
        rw [hq1.2.2.2 rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (lenR_ne h13 (by decide)).symm, rWR1]
      have rC2 : (gMid (execs (nwSerPre w src lenR) c)).data.regs rC = c.data.regs regC := by
        rw [hq1.2.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (lenR_ne h13 (by decide)).symm, rC1]
      refine ⟨rWR2, ?_⟩
      rw [rC2, hq1.1]; exact fits_mono hpre.2.2 (by simp; omega))
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => Nat.zero_le _)
  refine ⟨_, h2.mono (fun _ h => h) (fun c hpc hpre ⟨⟨_, hq1⟩, _⟩ => ?_)
    (fun _ _ _ => le_rfl) htle⟩
  have hq := DetB.queries h2.toDetB hNQ hpc hpre
  set d := execs (nwSerPre w src lenR) c
  set e := gMid d
  obtain ⟨m1, _, _, _, rWR1, _, ro1⟩ := nwSerPre_facts w src lenR h13 c
  have rC1 : d.data.regs rC = c.data.regs regC :=
    ro1 rC (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
  have rWR2 : e.data.regs rWR = w := by
    rw [hq1.2.2.2 rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (lenR_ne h13 (by decide)).symm, rWR1]
  have rC2 : e.data.regs rC = c.data.regs regC := by
    rw [hq1.2.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (lenR_ne h13 (by decide)).symm, rC1]
  obtain ⟨m3, rC3, ro3⟩ := nwSerPost_facts hw lenR h13 e rWR2
  have rL3 : (execs (nwSerPost lenR) e).data.regs lenR = (s.encode enc v).length := by
    rw [ro3 lenR (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide)),
      hq1.1, List.nil_append]
  have hpLen : (packBits w (s.encode enc v)).length = wordsFor w (s.encode enc v).length :=
    packBits_length hw (s.encode enc v)
  have hwfLe : wordsFor w (s.encode enc v).length ≤ (s.encode enc v).length :=
    wordsFor_le_self w (s.encode enc v).length
  have hHi : ∀ a, c.data.regs regC ≤ a →
      (execs (nwSerPost lenR) e).data.mem a =
        writeWords c.data.mem (c.data.regs regC) (packBits w (s.encode enc v)) a := fun a ha => by
    rw [m3, hq1.2.2.1 a (by rw [rC1]; exact ha), rC1, m1, List.nil_append]
  refine ⟨packBits w (s.encode enc v), ⟨rfl, rL3⟩, by omega, ?_,
    fun a ha => by rw [m3, hq1.2.1 a (by rw [rC1]; omega), m1], hHi,
    by change (execs (nwSerPost lenR) e).data.regs rC = _; rw [rC3, rC2, hq1.1, List.nil_append, hpLen],
    by rw [ro3 regHp (by decide) (by decide) (by decide),
        hq1.2.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (lenR_ne h13 (by decide)).symm,
        ro1 regHp (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm],
    hq, fun i hi => by
      obtain ⟨hs, hR, hC, h1', hZ, hW', hL⟩ := hKeep i hi
      obtain ⟨hx, ht, hi', hd, hn, hsb⟩ := nscr_ne hs
      rw [ro3 i hi' ht hC, hq1.2.2.2 i hx ht hi' hd hn hsb hL, ro1 i hR h1' hZ hW' hL]⟩
  intro k hk
  rw [hHi (c.data.regs regC + k) (Nat.le_add_right _ _)]
  exact wordsAt_writeWords c.data.mem (c.data.regs regC) (packBits w (s.encode enc v)) k hk

/-- **`compileSerBlock` meets `SerFSOKT`** for EVERY well-formed `WireSchema` (including `.fixed`,
`.bytes`, `.blob`, `.list`, and `.tagged`), parameterized by explicit heap ceiling `H`, with
linear bit-length budget `s.serTD` and exact `packBits w (s.encode enc v)` output. -/
theorem compileSerBlock_serFSOKT (hw : 0 < w) (h13 : 13 ≤ lenR.val) {t : Ty S}
    (s : WireSchema S t) (hW : s.WF w) (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H : Nat) (src : Fin numRegs) {Keep : Fin numRegs → Prop}
    (hKeep : ∀ i, Keep i → SerKeepN lenR i)
    (hc : BlockAt p o (compileSerBlock w src lenR s o)) :
    SerFSOKT (spec := spec) w M enc p o s.serBlockLen s.serStk hb H src regC lenR Keep t
      (s.Valid enc) (fun v => s.serTD (s.encode enc v).length)
      (fun n ws v => ws = packBits w (s.encode enc v) ∧ n = (s.encode enc v).length) := by
  refine ⟨fun v hV => ?_, fun v hV => ?_⟩
  · obtain ⟨g, hg⟩ := compileSerBlock_detBT (spec := spec) (enc := enc) hw h13 s hW M p o hb H
      src hKeep hc v hV
    exact ⟨g, hg.toDetB.mono (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.2⟩) le_rfl⟩
  · obtain ⟨_, hg⟩ := compileSerBlock_detBT (spec := spec) (enc := enc) hw h13 s hW M p o hb H
      src hKeep hc v hV
    exact hg.toBlockExitsTouched

/-- **Master Serializer Soundness Theorem (`compileSer_sound`)**:
for EVERY `WireSchema S t` (all 11 constructors, including `.fixed`, `.bytes`, `.blob`, `.list`,
`.tagged`) and `BaseCodec S`, certifies in ONE theorem (parameterized by explicit heap ceiling `H`):
1. exact code length (`s.serBlockLen`),
2. `QFree` (zero oracle queries),
3. `SmallP N` (every immediate and jump target `≤ N`),
4. `SerFSOKT` (`SerFSOK` + `BlockExitsTouched`, hence `BlockTouched`) with monotone linear `s.serTD`,
5. exact semantic output (`ws = packBits w (s.encode bc.enc v)` and `n = (s.encode bc.enc v).length`),
6. exact round-trip invertibility (`s.decode bc.dec (s.encode bc.enc v ++ rest) = some (v, rest)`). -/
theorem compileSer_sound (hw : 0 < w) (h13 : 13 ≤ lenR.val) (bc : BaseCodec S) {t : Ty S}
    (s : WireSchema S t) (hW : s.WF w) (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H N : Nat) (src : Fin numRegs) {Keep : Fin numRegs → Prop}
    (hKeep : ∀ i, Keep i → SerKeepN lenR i)
    (hwN : w ≤ N) (hmax : s.serMaxK ≤ N) (hoN : o + s.serBlockLen ≤ N)
    (hc : BlockAt p o (compileSerBlock w src lenR s o)) :
    (compileSerBlock w src lenR s o).length = s.serBlockLen ∧
    QFree (compileSerBlock w src lenR s o) ∧
    SmallP N (compileSerBlock w src lenR s o) ∧
    Monotone s.serTD ∧
    SerFSOKT (spec := spec) w M bc.enc p o s.serBlockLen s.serStk hb H src regC lenR Keep t
      (s.Valid bc.enc) (fun v => s.serTD (s.encode bc.enc v).length)
      (fun n ws v => ws = packBits w (s.encode bc.enc v) ∧ n = (s.encode bc.enc v).length) ∧
    (∀ v rest, s.Valid bc.enc v → s.decode bc.dec (s.encode bc.enc v ++ rest) = some (v, rest)) :=
  ⟨compileSerBlock_length w src lenR s o,
   qfree_compileSerBlock w src lenR s o,
   sp_compileSerBlock hw hwN src lenR s hmax o hoN,
   s.serTD_mono,
   compileSerBlock_serFSOKT (spec := spec) hw h13 s hW M p o hb H src hKeep hc,
   fun v rest hV => s.decode_encode bc v rest hV⟩

/-- Zero-stack specialization (`s.noList = true` + unconditional `s.Valid`): produces a genuine
`Native.SerI.NSerI` node for `compileSerCode lenR s π`. -/
@[expose] def compileSer_toNSerI (h13 : 13 ≤ lenR.val) {t : Ty S} (s : WireSchema S t)
    (hW : s.WF w) (hNL : s.noList = true) (hV : ∀ v, s.Valid enc v) (π : List Bool) :
    NSerI w enc lenR t π where
  code := compileSerCode lenR s π
  len := s.serLen π
  code_length := compileSerCode_length lenR s π
  qfree := qfree_compileSerCode lenR s π
  bits := s.encode enc
  time := s.serTime enc π
  bits_le_time := s.encode_length_le_serTime enc π
  ok {ι spec _ _} M p o hb H R v acc hc := by
    have hstk := s.serStk_eq_zero_of_noList hNL
    obtain ⟨g, hg⟩ := compileSerCode_detBT (spec := spec) (w := w) (M := M) (p := p)
      (enc := enc) h13 s π o hb H R v acc hW (hV v) hc
    rw [hstk] at hg
    exact ⟨g, hg.toDetB.mono' (fun _ h => NSerPreS.ofNSerPre h)
      (fun _ _ _ hq => hq.toWrPost_zero) le_rfl⟩

/-- Zero-stack specialization: produces `NSerIT` (`NSerI` + canonical `BlockExitsTouched`). -/
@[expose] def compileSer_nserIT (h13 : 13 ≤ lenR.val) {t : Ty S} (s : WireSchema S t)
    (hW : s.WF w) (hNL : s.noList = true) (hV : ∀ v, s.Valid enc v) (π : List Bool) :
    NSerIT w enc lenR t π where
  base := compileSer_toNSerI h13 s hW hNL hV π
  touched {ι spec _ _} M p o hb H R v acc hc := by
    have hstk := s.serStk_eq_zero_of_noList hNL
    obtain ⟨_, hg⟩ := compileSerCode_detBT (spec := spec) (w := w) (M := M) (p := p)
      (enc := enc) h13 s π o hb H R v acc hW (hV v) hc
    rw [hstk] at hg
    exact (hg.mono (fun _ h => NSerPreS.ofNSerPre h) (fun _ _ _ hq => hq)
      (fun _ _ _ => le_rfl) le_rfl).toBlockExitsTouched

/-- Zero-stack specialization (`s.noList = true` + unconditional `s.Valid`): produces `SerFOKT`
(`Codec.SerFOK` + canonical `BlockExitsTouched`) directly for `compileSerBlock`. -/
theorem compileSer_serFOKT (hw : 0 < w) (h13 : 13 ≤ lenR.val) {t : Ty S}
    (s : WireSchema S t) (hW : s.WF w) (hNL : s.noList = true) (hV : ∀ v, s.Valid enc v)
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb : Nat) (src : Fin numRegs)
    {Keep : Fin numRegs → Prop} (hKeep : ∀ i, Keep i → SerKeepN lenR i)
    (hc : BlockAt p o (compileSerBlock w src lenR s o)) :
    SerFOKT (spec := spec) w M enc p o s.serBlockLen hb src regC lenR Keep t
      (fun v => s.serTD (s.encode enc v).length)
      (fun n ws v => ws = packBits w (s.encode enc v) ∧ n = (s.encode enc v).length) := by
  have hstk := s.serStk_eq_zero_of_noList hNL
  have hEach : ∀ v : t.denote, ∃ g, DetBT (spec := spec) w M p o s.serBlockLen
      (SerFPre w enc hb src regC (s.serTD (s.encode enc v).length) t v) g
      (SerFPost regC lenR Keep (s.serTD (s.encode enc v).length)
        (fun n ws v => ws = packBits w (s.encode enc v) ∧ n = (s.encode enc v).length) v)
      (s.serTD (s.encode enc v).length)
      (fun c => c.data.regs regC + s.serTD (s.encode enc v).length) := by
    intro v
    refine detBT_param _ (fun c => c.data.regs regHp)
      (fun H c => SerFPre w enc hb src regC (s.serTD (s.encode enc v).length) t v c ∧
        c.data.regs regHp = H)
      _ _ (fun _ h => ⟨h, rfl⟩) fun H => ?_
    obtain ⟨g, hg⟩ := compileSerBlock_detBT (spec := spec) (enc := enc) hw h13 s hW M p o hb H
      src hKeep hc v (hV v)
    rw [hstk] at hg
    exact ⟨g, hg.mono
      (fun c ⟨hpre, hH⟩ => by subst hH; exact (serFSPre_zero_iff hb src regC _ t v c).2 hpre)
      (fun c _ _ hpost => (serFSPost_zero_iff regC lenR Keep _ _ v c _).1 hpost)
      (fun _ _ _ => le_rfl) le_rfl⟩
  refine ⟨fun v => ?_, fun v => ?_⟩
  · obtain ⟨g, hg⟩ := hEach v
    exact ⟨g, hg.toDetB.mono (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.2⟩) le_rfl⟩
  · obtain ⟨_, hg⟩ := hEach v
    exact hg.toBlockExitsTouched

/-- Zero-stack `Phase.SerOK` + `BlockExitsTouched` (`SerOKT`) for `compileSerBlock` on any
list-free (`s.noList = true`) schema whose values are valid and bounded by `2 * serTD ≤ tS`.
The unpacked bit output equals `s.encode bc.enc v ++ pad` (`pad.length < w`) and prefix-decodes
directly back to `v` via `s.decode bc.dec`. -/
theorem compileSer_serOKT (hw : 0 < w) (bc : BaseCodec S) {t : Ty S}
    (s : WireSchema S t) (hW : s.WF w) (hNL : s.noList = true) (hV : ∀ v, s.Valid bc.enc v)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax tS : Nat)
    (htS : ∀ v : t.denote, 2 * s.serTD (s.encode bc.enc v).length ≤ tS)
    (hc : BlockAt p o (compileSerBlock w regX regLen s o)) :
    SerOKT (spec := spec) w M bc.enc p o s.serBlockLen HB Hmax tS t
      (fun bs v => ∃ k, k < w ∧ bs = s.encode bc.enc v ++ List.replicate k false ∧
        s.decode bc.dec bs = some (v, List.replicate k false)) := by
  have h13 : 13 ≤ regLen.val := by decide
  have hFOKT := compileSer_serFOKT (spec := spec) (enc := bc.enc) hw h13 s hW hNL hV M p o HB regX
    (Keep := SerKeepN regLen) (fun _ h => h) hc
  refine ⟨⟨tS / 2, tS / 2, by omega, fun v => ?_⟩, fun v => ?_⟩
  · obtain ⟨g, hg⟩ := hFOKT.1 v
    have hvB : s.serTD (s.encode bc.enc v).length ≤ tS / 2 := by have := htS v; omega
    refine ⟨g, hg.mono ?_ ?_ hvB⟩
    · rintro c ⟨hpc, hR, hC, _, hHm, hFit⟩
      dsimp only
      exact ⟨hpc, hR, by omega, by rw [hC]; exact fits_mono hFit (by omega)⟩
    · rintro c c' ⟨_, _, hC, _, _, _⟩ ⟨hpc', ws, ⟨rfl, _⟩, hlen, hm, hC', hHp, _, hKeep⟩
      dsimp only at hlen
      obtain ⟨k, hk, hflat⟩ := packBits_spec hw (s.encode bc.enc v)
      have hdec := s.decode_encode bc v (List.replicate k false) (hV v)
      exact ⟨hpc', packBits w (s.encode bc.enc v), ⟨k, hk, hflat, by rw [hflat]; exact hdec⟩,
        by omega, hm, hC', hHp, hKeep regFp serKeepN_regFp_regLen,
        hKeep regOut serKeepN_regOut_regLen, hKeep regSt serKeepN_regSt_regLen⟩
  · have hvB : s.serTD (s.encode bc.enc v).length ≤ tS / 2 := by have := htS v; omega
    exact (hFOKT.2 v).mono
      (fun c _ ⟨hR, hC, _, hHm, hFit⟩ => by
        dsimp only
        exact ⟨hR, by omega, by rw [hC]; exact fits_mono hFit (by omega)⟩)
      (fun c _ ⟨_, hC, _, _, _⟩ => by dsimp only; rw [hC]; omega)

/-- **Phase-level Serializer Soundness Theorem (`compileSerPhase_sound`)**:
compiles `compileSerPhaseCode w s extra o` (`phaseSerPrologue (extra + s.serStk) ++
compileSerBlock w regX regLen s (o + 3)`) and works uniformly for **BOTH `s.serStk = 0` AND
stack-buffered `s.serStk > 0`** (and any `extra ≥ 0`), discharging:
1. exact code length (`s.serPhaseLen`),
2. `QFree` and `SmallP N`,
3. `SerPhaseOKT` (`Phase.SerHaltPost` with exact `haltOut w regOut regLen c' = s.encode bc.enc v` +
   canonical `BlockExitsTouched` / `BlockTouched` below `c.data.regs regHp + tS`),
4. round-trip invertibility (`s.decode bc.dec (s.encode bc.enc v ++ rest) = some (v, rest)`). -/
theorem compileSerPhase_sound (hw : 0 < w) (bc : BaseCodec S) {t : Ty S} (s : WireSchema S t)
    (hW : s.WF w) (M : RAMMacros) (p : RAMProgram numRegs)
    (o extra HB Hmax tS N : Nat) (P : t.denote → Prop)
    (hP : ∀ v, P v → s.Valid bc.enc v)
    (htS : ∀ v, P v → extra + s.serStk + s.serTD (s.encode bc.enc v).length ≤ tS)
    (hwN : w ≤ N) (hoff : extra + s.serStk ≤ N) (hmax : s.serMaxK ≤ N)
    (hoN : o + s.serPhaseLen ≤ N)
    (hc : BlockAt p o (compileSerPhaseCode w s extra o)) :
    (compileSerPhaseCode w s extra o).length = s.serPhaseLen ∧
    QFree (compileSerPhaseCode w s extra o) ∧
    SmallP N (compileSerPhaseCode w s extra o) ∧
    SerPhaseOKT (spec := spec) w M bc.enc p o s.serPhaseLen extra HB Hmax tS t P
      (fun bs v => bs = s.encode bc.enc v) ∧
    (∀ v rest, s.Valid bc.enc v → s.decode bc.dec (s.encode bc.enc v ++ rest) = some (v, rest)) := by
  have h13 : 13 ≤ regLen.val := by decide
  obtain ⟨hbPro, hbSer⟩ := blockAt_app hc (phaseSerPrologue_length (extra + s.serStk))
  have hEach : ∀ v : t.denote, P v →
      ∃ g, DetBT (spec := spec) w M p o s.serPhaseLen
        (SerPhasePre w bc.enc extra HB Hmax tS t v) g
        (SerHaltPost w tS (fun bs u => bs = s.encode bc.enc u) v) (3 + tS)
        (fun c => c.data.regs regHp + tS) := by
    intro v hvP
    have hV : s.Valid bc.enc v := hP v hvP
    have htv : extra + s.serStk + s.serTD (s.encode bc.enc v).length ≤ tS := htS v hvP
    refine detBT_param _ (fun c => c.data.regs regHp)
      (fun hp0 c => SerPhasePre w bc.enc extra HB Hmax tS t v c ∧ c.data.regs regHp = hp0)
      _ _ (fun _ h => ⟨h, rfl⟩) fun hp0 => ?_
    have hPro := detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      (phaseSerPrologue (extra + s.serStk)) o hbPro
      (fun c => SerPhasePre w bc.enc extra HB Hmax tS t v c ∧ c.data.regs regHp = hp0)
      (fun c => c.data.regs regHp + tS)
      (fun c ⟨⟨_, _, hHm, hFit⟩, _⟩ =>
        phaseSerPrologue_safe w (extra + s.serStk) c
          (fits_mono hFit (by omega)) (fits_mono hFit (by omega)))
      (fun _ _ _ => instrsTouchedBelow_of_noMem _ _ (allNoMem_phaseSerPrologue _) _)
    obtain ⟨gS, hS⟩ := compileSerBlock_detBT (spec := spec) (enc := bc.enc) hw h13 s hW M p (o + 3)
      HB (hp0 + extra) regX (Keep := SerKeepN regLen) (fun _ h => h) hbSer v hV
    have hSeq := detBT_seq hPro hS
      (fun c _ ⟨⟨hRep, _, hHm, hFit⟩, hhp0⟩ _ => by
        obtain ⟨_, eC, _, _, _, eX, eM⟩ := phaseSerPrologue_exec (extra + s.serStk) c
        refine ⟨by rw [eX, eM, ← hhp0]; exact hRep, by rw [eC, hhp0]; omega, ?_⟩
        rw [eC]; exact fits_mono hFit (by omega))
      (fun _ _ _ => le_rfl)
      (fun c _ _ _ => by
        rw [(phaseSerPrologue_exec (extra + s.serStk) c).2.1]; omega)
    have hlenEq : (phaseSerPrologue (extra + s.serStk)).length + s.serBlockLen = s.serPhaseLen := by
      simp [WireSchema.serPhaseLen]
    refine ⟨_, (hSeq.len_eq hlenEq).mono (fun _ h => h) (fun c _ ⟨⟨_, _, hHm, hFit⟩, _⟩ ⟨_, hpost⟩ => ?_)
      (fun _ _ _ => le_rfl) (by simp only [phaseSerPrologue_length]; omega)⟩
    obtain ⟨eOut, eC, eHp, eFp, eSt, _, eM⟩ := phaseSerPrologue_exec (extra + s.serStk) c
    obtain ⟨ws, ⟨rfl, hlenR⟩, hwsL, hW1, hBelow, _, _, hHp', _, hKeep'⟩ := hpost
    have hFp' := hKeep' regFp serKeepN_regFp_regLen
    have hOut' := hKeep' regOut serKeepN_regOut_regLen
    have hSt' := hKeep' regSt serKeepN_regSt_regLen
    have hwf : wordsFor w (s.encode bc.enc v).length = (packBits w (s.encode bc.enc v)).length :=
      (packBits_length hw (s.encode bc.enc v)).symm
    have hmW := mem_eq_writeWords_self hW1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [haltOut]
      rw [hlenR, hOut', eOut, ← eC, hmW, unpackWords_writeWords_packBits hw]
    · rw [hOut', eOut, hlenR, hwf]
      exact fits_mono hFit (by omega)
    · rw [hHp', eHp]
    · rw [hFp', eFp]
    · rw [hSt', eSt]
    · intro a ha
      rw [hBelow a (by rw [eC]; omega), eM]
    · rw [hlenR, hwf]; omega
  refine ⟨compileSerPhaseCode_length w s extra o,
    qfree_compileSerPhaseCode w s extra o,
    sp_compileSerPhaseCode hw hwN s extra hoff hmax o hoN,
    ⟨fun v hvP => ?_, fun v hvP => ?_⟩,
    fun v rest hV => s.decode_encode bc v rest hV⟩
  · obtain ⟨g, hg⟩ := hEach v hvP
    exact ⟨g, hg.toDetB.mono (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.2⟩) le_rfl⟩
  · obtain ⟨_, hg⟩ := hEach v hvP
    exact hg.toBlockExitsTouched

end SerSHelpers
end SerSound

end Computational.Proofs.WordRAM.Compile.CodecSchema.SerSound
