/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileCodec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileRed2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.DslWordCodecProofs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Shift1Det  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscCore

/-!
# Concrete codec phases for the compiled two-stage transducer (`CompileCodec2`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompileCodec2

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMSnapshot RAMInstr
  RAMBinOp ramLoad Fits wordBits unpackWords writeWords TwoStageRAMTransducer)
open _root_.ReductionDsl (Sig Ty Env Ops Iface GameCodec TwoStageCostedReduction)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr FrameDiscipline
  wireSpec AnsPred)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll straight_spec AgreeOn
  Repr_transfer Repr_stable)
open Computational.Proofs.WordRAM.Compile.Templates.Common (det_seq block_mono)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltSnap haltOut)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT regSt regOut regLen DesOK DesPre
  DesPost SerHaltPre SerHaltPost serPreCode serPostCode serPreCode_exec serPreCode_safe
  serPostCode_exec serPostCode_safe wordsFor_mul unpackWords_writeWords blockSpec_choose
  det_post stStoreCode stStoreCode_safe desStore_facts finLoadCode finLoadCode_safe
  finLoadCode_exec pairLoadCode pairLoadCode_exec pairLoadCode_safe InvN Hmax WidthOK LayoutOK
  InOK fits_mono loadCfg ramLoad_eq writeWords_input_lt writeWords_input_ge)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode phaseProg DesSerOK)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2 compileRed2)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode frameDiscipline_mono
  blockAt_whole initPC handlePC)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompileSim (SerOKP serHalt_spec_serOKP DesSerOKG)
open OracleSpec

/-! ## 1. Generic assembly -/

section Glue

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : ReductionDsl.Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

@[expose] def DesSerOKV (I : ReductionDsl.Iface S T) [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (pc : PhaseCode)
    (p : RAMProgram numRegs) (lB tB : Nat) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} (t : Ty S) (ρ : Env Γ) {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop) (G : t.denote → Prop) : Prop :=
  ∃ (c0 : RAMCfg numRegs) (tP tS hw : Nat) (gP gS : RAMCfg numRegs → RAMCfg numRegs) (hb : Nat)
    (PreS : RAMCfg numRegs → Prop),
    ramLoad w snap bs = some c0 ∧ tP ≤ pc.tPre ∧ tS + hw ≤ pc.tSuf ∧
    BlockSpec (spec := wireSpec I) w M p 0 pc.pre.length (fun c => c = c0) (fun _ _ => True) tP
      (fun c => pure (some (gP c))) ∧
    FramePre w enc ρ pc.offs hb pc.dst pc.room tB (gP c0) ∧
    BlockSpec (spec := wireSpec I) w M p (pc.pre.length + lB) pc.suf.length PreS
      (fun _ _ => True) tS (fun c => pure (some (gS c))) ∧
    ∀ tm, tm ≤ tB → ∀ v c', c'.pc = pc.pre.length + lB →
      FrameDiscipline w enc t hb pc.dst pc.room tm (gP c0) v c' → G v →
      PreS c' ∧
      MainSecurity.Fits w ((gS c').data.regs pc.ptr + MainSecurity.wordsFor w ((gS c').data.regs pc.len)) ∧
      MainSecurity.wordsFor w ((gS c').data.regs pc.len) ≤ hw ∧
      Rel (haltOut w pc.ptr pc.len (gS c'), haltSnap w pc.ptr pc.len (gS c')) (m v)

theorem desSerOK_of_V {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {pc : PhaseCode} {p : RAMProgram numRegs} {lB tB : Nat} {snap : RAMSnapshot numRegs}
    {bs : List Bool} {Γ : List (Ty S)} {t : Ty S} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : DesSerOKV I w M enc pc p lB tB snap bs t ρ m Rel (fun _ => True)) :
    DesSerOK I w M enc pc p lB tB snap bs t ρ m Rel :=
  let ⟨c0, tP, tS, hw, gP, gS, hb, PreS, h1, h2, h3, h4, h5, h6, h7⟩ := h
  ⟨c0, tP, tS, hw, gP, gS, hb, PreS, h1, h2, h3, h4, h5, h6, fun tm htm v c' hpc hD => h7 tm htm v c' hpc hD trivial⟩

theorem desSerOKG_of_V {O : Ops S} {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {pc : PhaseCode} {p : RAMProgram numRegs} {lB tB : Nat} {snap : RAMSnapshot numRegs}
    {bs : List Bool} {Γ : List (Ty S)} {t : Ty S} {cm : ReductionDsl.Comp O I Γ t} {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : DesSerOKV I w M enc pc p lB tB snap bs t ρ m Rel
      (fun v => v ∈ Computational.Proofs.WordRAM.Compile.Interface.gsupp I A
        (Computational.Proofs.WordRAM.Compile.Interface.wireEval cm ρ))) :
    DesSerOKG I w M enc A pc p lB tB snap bs cm ρ m Rel := h

theorem desSerOK_haltV (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (pc : PhaseCode) (body : RAMProgram numRegs) (lB tB : Nat)
    (lD HB Hm tD tS tSH : Nat) {Qt St : Ty S} (des sufH : RAMProgram numRegs)
    (glueS glueL : List (RAMInstr numRegs)) (hb : Nat)
    (hlD : des.length = lD) (hlB : body.length = lB)
    (hpre : pc.pre = des ++ glueS) (hsuf : pc.suf = glueL ++ sufH)
    (hptr : pc.ptr = regOut) (hlen : pc.len = regLen)
    (htP : tD + glueS.length ≤ pc.tPre) (htS : glueL.length + tSH ≤ pc.tSuf)
    (InD : List Bool → Qt.denote → Prop)
    (hDes : DesOK (spec := wireSpec I) w M enc (phaseProg pc body) 0 lD HB tD Qt InD)
    (Out : List Bool → St.denote → Prop) (Pser : St.denote → Prop)
    (hH_in : ∃ (tSH' hw' : Nat) (gH : RAMCfg numRegs → RAMCfg numRegs),
      tSH' + hw' ≤ tSH ∧
      BlockSpec (spec := wireSpec I) w M (phaseProg pc body)
        (lD + glueS.length + lB + glueL.length) sufH.length
        (fun c => ∃ v, Pser v ∧ SerHaltPre w enc HB Hm tS St v c)
        (fun c c' => ∀ v, Pser v → SerHaltPre w enc HB Hm tS St v c → SerHaltPost w hw' Out v c c')
        tSH' (fun c => pure (some (gH c))))
    (snap : RAMSnapshot numRegs) (bs : List Bool) (c0 : RAMCfg numRegs)
    (hload : ramLoad w snap bs = some c0) (q : Qt.denote) (hq : InD bs q)
    (hDpre : DesPre w HB tD bs c0)
    {Γ : List (ReductionDsl.Ty S)} (ρ : Env Γ) {t : Ty S} {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop) (G : t.denote → Prop)
    (hmid : ∀ cD, DesPost w enc HB tD Qt q c0 cD →
      SafeAll w glueS cD ∧ FramePre w enc ρ pc.offs hb pc.dst pc.room tB (execs glueS cD) ∧
      ∀ v c', FrameDiscipline w enc t hb pc.dst pc.room tB (execs glueS cD) v c' → G v →
        SafeAll w glueL c' ∧ ∃ u, Pser u ∧ SerHaltPre w enc HB Hm tS St u (execs glueL c') ∧
          ∀ c'', Out (haltOut w regOut regLen c'') u →
            c''.data.regs regHp = (execs glueL c').data.regs regHp →
            c''.data.regs regFp = (execs glueL c').data.regs regFp →
            c''.data.regs Computational.Proofs.WordRAM.Compile.Phase.regSt =
              (execs glueL c').data.regs Computational.Proofs.WordRAM.Compile.Phase.regSt →
            (∀ a, a < (execs glueL c').data.regs regHp → c''.data.mem a = (execs glueL c').data.mem a) →
            Rel (haltOut w regOut regLen c'', haltSnap w regOut regLen c'') (m v)) :
    DesSerOKV I w M enc pc (phaseProg pc body) lB tB snap bs t ρ m Rel G := by
  set P := phaseProg pc body with hPdef
  have h0 : BlockAt P 0 (des ++ glueS ++ body ++ glueL ++ sufH ++ [.halt pc.ptr pc.len]) := by
    rw [hPdef]; simp only [phaseProg, hpre, hsuf, List.append_assoc]; exact blockAt_whole _
  have hgS : BlockAt P lD glueS := by blk_get h0
  have hgL : BlockAt P (lD + glueS.length + lB) glueL := by blk_get h0
  have hpl : pc.pre.length = lD + glueS.length := by simp [hpre, hlD]
  have hsl : pc.suf.length = glueL.length + sufH.length := by simp [hsuf]
  obtain ⟨gD, hD⟩ := hDes bs q hq
  have hPre := det_seq (o := 0)
    (block_mono hD (Pre' := fun c => c = c0) (fun _ _ h => h ▸ hDpre) (fun _ _ _ _ _ h => h) le_rfl)
    (by simpa using straight_spec (spec := wireSpec I) w M P glueS lD hgS)
    (by rintro _ - rfl - hpost; exact (hmid _ hpost).1)
  obtain ⟨-, hPpost, -⟩ := det_post hPre (Computational.Proofs.WordRAM.Compile.PhaseSim.ramLoad_pc hload) rfl
  obtain ⟨-, hFP, hFD⟩ := hmid _ hPpost
  set c1 := execs glueS (gD c0)
  obtain ⟨tSH', hw', gH, hSH_le, hH⟩ := hH_in
  let FD : t.denote → RAMCfg numRegs → Prop := fun v c' =>
    FrameDiscipline w enc t hb pc.dst pc.room tB c1 v c' ∧ G v
  have hSfx := det_seq (block_mono (straight_spec (spec := wireSpec I) w M P glueL _ hgL)
      (Pre' := fun c => ∃ v, FD v c) (fun c _ h => (hFD h.choose c h.choose_spec.1 h.choose_spec.2).1)
      (fun _ _ _ _ _ h => h) le_rfl) hH (fun _ _ ⟨v, hv, hg⟩ _ _ =>
        let ⟨u, hPu, hu, _⟩ := (hFD v _ hv hg).2; ⟨u, hPu, hu⟩)
  refine ⟨c0, tD + glueS.length, glueL.length + tSH', hw', fun c => execs glueS (gD c),
    fun c => gH (execs glueL c), hb, fun c => ∃ v, FD v c, hload, htP, by omega,
    hpl ▸ block_mono hPre (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl, hFP,
    hpl ▸ hsl ▸ block_mono hSfx (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl, ?_⟩
  intro tm htm v c' hpc hv hg; rw [hpl] at hpc
  have hv' := frameDiscipline_mono hv htm
  obtain ⟨-, u, hPu, hSH, hR⟩ := hFD v c' hv' hg
  obtain ⟨-, -, hHpost⟩ := (det_post hSfx (c := c') hpc ⟨v, hv', hg⟩).2
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hHpost u hPu hSH
  exact ⟨⟨v, hv', hg⟩, by rw [hptr, hlen]; exact o2, by rw [hlen]; exact o7, by rw [hptr, hlen]; exact hR _ o1 o3 o4 o5 o6⟩

theorem desSerOK_glueV (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (pc : PhaseCode) (body : RAMProgram numRegs) (lB tB : Nat)
    (lD lS HB Hm tD tS : Nat) {Qt St : Ty S} (des ser : RAMProgram numRegs)
    (glueS glueL : List (RAMInstr numRegs)) (hb : Nat)
    (hlD : des.length = lD) (hlS : ser.length = lS) (hlB : body.length = lB)
    (hpre : pc.pre = des ++ glueS) (hsuf : pc.suf = glueL ++ (serPreCode ++ (ser ++ serPostCode w)))
    (hptr : pc.ptr = regOut) (hlen : pc.len = regLen)
    (hw : 0 < w) (htP : tD + glueS.length ≤ pc.tPre) (htS : glueL.length + (tS + 5) ≤ pc.tSuf)
    (InD : List Bool → Qt.denote → Prop)
    (hDes : DesOK (spec := wireSpec I) w M enc (phaseProg pc body) 0 lD HB tD Qt InD)
    (Out : List Bool → St.denote → Prop) (Pser : St.denote → Prop)
    (hser : SerOKP (spec := wireSpec I) w M enc (phaseProg pc body)
      (lD + glueS.length + lB + glueL.length + 2) lS HB Hm tS St Pser Out)
    (snap : RAMSnapshot numRegs) (bs : List Bool) (c0 : RAMCfg numRegs)
    (hload : ramLoad w snap bs = some c0) (q : Qt.denote) (hq : InD bs q)
    (hDpre : DesPre w HB tD bs c0)
    {Γ : List (ReductionDsl.Ty S)} (ρ : Env Γ) {t : Ty S} {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop) (G : t.denote → Prop)
    (hmid : ∀ cD, DesPost w enc HB tD Qt q c0 cD →
      SafeAll w glueS cD ∧ FramePre w enc ρ pc.offs hb pc.dst pc.room tB (execs glueS cD) ∧
      ∀ v c', FrameDiscipline w enc t hb pc.dst pc.room tB (execs glueS cD) v c' → G v →
        SafeAll w glueL c' ∧ ∃ u, Pser u ∧ SerHaltPre w enc HB Hm tS St u (execs glueL c') ∧
          ∀ c'', Out (haltOut w regOut regLen c'') u →
            c''.data.regs regHp = (execs glueL c').data.regs regHp →
            c''.data.regs regFp = (execs glueL c').data.regs regFp →
            c''.data.regs Computational.Proofs.WordRAM.Compile.Phase.regSt =
              (execs glueL c').data.regs Computational.Proofs.WordRAM.Compile.Phase.regSt →
            (∀ a, a < (execs glueL c').data.regs regHp → c''.data.mem a = (execs glueL c').data.mem a) →
            Rel (haltOut w regOut regLen c'', haltSnap w regOut regLen c'') (m v)) :
    DesSerOKV I w M enc pc (phaseProg pc body) lB tB snap bs t ρ m Rel G := by
  set P := phaseProg pc body with hPdef
  have h0 : BlockAt P 0 (des ++ glueS ++ body ++ glueL ++ serPreCode ++ ser ++ serPostCode w ++ [.halt pc.ptr pc.len]) := by
    rw [hPdef]; simp only [phaseProg, hpre, hsuf, List.append_assoc]; exact blockAt_whole _
  refine desSerOK_haltV w M enc pc body lB tB lD HB Hm tD tS (tS + 5) des
    (serPreCode ++ (ser ++ serPostCode w)) glueS glueL hb hlD hlB hpre hsuf hptr hlen htP htS InD
    hDes Out Pser ?_ snap bs c0 hload q hq hDpre ρ m Rel G hmid
  rw [show (serPreCode ++ (ser ++ serPostCode w)).length = 2 + lS + 3 by simp [hlS, serPreCode, serPostCode]; omega]
  exact serHalt_spec_serOKP (spec := wireSpec I) w hw M enc P (lD + glueS.length + lB + glueL.length)
    lS HB Hm tS St Pser Out (by blk_get h0) hser (by blk_get h0 [serPreCode])

end Glue

/-! ## 2. Helpers -/

section Helpers

@[expose] def cdLoadCode (dst : Nat) : List (RAMInstr numRegs) := [.load regSt regFp] ++ finLoadCode dst

theorem cdLoadCode_exec (dst : Nat) (c : RAMCfg numRegs) :
    (execs (cdLoadCode dst) c).data.regs regX = c.data.mem (c.data.regs regFp + dst) ∧
    (execs (cdLoadCode dst) c).data.regs regSt = c.data.mem (c.data.regs regFp) ∧
    (execs (cdLoadCode dst) c).data.regs regHp = c.data.regs regHp ∧
    (execs (cdLoadCode dst) c).data.regs regFp = c.data.regs regFp ∧
    (execs (cdLoadCode dst) c).data.mem = c.data.mem := by
  simp [cdLoadCode, finLoadCode, exec, RAMData.set, Function.update, RAMBinOp.eval, regFp, regHp, regSt, regX, regC]

theorem cdLoadCode_safe (w dst : Nat) (c : RAMCfg numRegs) (h1 : Fits w dst)
    (h2 : Fits w (c.data.regs regFp + dst)) : SafeAll w (cdLoadCode dst) c :=
  ⟨trivial, finLoadCode_safe w dst _ h1 (by simpa [exec, RAMData.set, Function.update, regFp, regSt] using h2)⟩

theorem upd3_apply (m : Nat → Nat) (a b c FB : Nat) :
    Function.update (Function.update (Function.update m FB a) (FB + 1) b) (FB + 2) c FB = a ∧
    Function.update (Function.update (Function.update m FB a) (FB + 1) b) (FB + 2) c (FB + 1) = b ∧
    Function.update (Function.update (Function.update m FB a) (FB + 1) b) (FB + 2) c (FB + 2) = c ∧
    ∀ z, (z < FB ∨ FB + 2 < z) →
      Function.update (Function.update (Function.update m FB a) (FB + 1) b) (FB + 2) c z = m z := by
  refine ⟨?_, ?_, Function.update_self .., fun z hz => ?_⟩ <;>
    (simp only [Function.update_apply]; split_ifs <;> first | rfl | omega)

@[expose] def store3Code (FB : Nat) (rA rB rC : Fin numRegs) : List (RAMInstr numRegs) :=
  [.const regFp FB, .store regFp rA, .const regLen 1, .bin .add regOut regFp regLen,
    .store regOut rB, .bin .add regOut regOut regLen, .store regOut rC]

@[expose] def splitCode (src : Fin numRegs) : List (RAMInstr numRegs) :=
  [.const regT 1, .bin .add regC src regT, .load regC regC, .load regT src]

@[expose] def resGlue (FB : Nat) : List (RAMInstr numRegs) := splitCode regSt ++ store3Code FB regC regT regX

@[expose] def finGlue (FB : Nat) : List (RAMInstr numRegs) := splitCode regX ++ store3Code FB regSt regT regC

theorem resGlue_exec (FB : Nat) (c : RAMCfg numRegs) :
    (execs (resGlue FB) c).data.regs regFp = FB ∧
    (execs (resGlue FB) c).data.regs regHp = c.data.regs regHp ∧
    (execs (resGlue FB) c).data.mem =
      Function.update (Function.update (Function.update c.data.mem FB
        (c.data.mem (c.data.regs regSt + 1))) (FB + 1) (c.data.mem (c.data.regs regSt))) (FB + 2)
        (c.data.regs regX) := by
  simp [resGlue, splitCode, store3Code, exec, RAMData.set, Function.update,
    RAMBinOp.eval, regFp, regHp, regSt, regX, regC, regT, regOut, regLen]

theorem resGlue_safe (w FB : Nat) (c : RAMCfg numRegs) (h1 : Fits w (FB + 2))
    (h2 : Fits w (c.data.regs regSt + 1)) : SafeAll w (resGlue FB) c := by
  simp [resGlue, splitCode, store3Code, SafeAll, Prims.Safe, exec, RAMData.set, Function.update,
    RAMBinOp.eval, regFp, regSt, regX, regC, regT, regOut, regLen]
  exact ⟨fits_mono (by omega) h1, by simpa [regSt] using h2, fits_mono (by omega) h1,
    fits_mono (by omega) h1, fits_mono (by omega) h1, h1⟩

theorem finGlue_exec (FB : Nat) (c : RAMCfg numRegs) :
    (execs (finGlue FB) c).data.regs regFp = FB ∧
    (execs (finGlue FB) c).data.regs regHp = c.data.regs regHp ∧
    (execs (finGlue FB) c).data.regs regSt = c.data.regs regSt ∧
    (execs (finGlue FB) c).data.mem =
      Function.update (Function.update (Function.update c.data.mem FB (c.data.regs regSt))
        (FB + 1) (c.data.mem (c.data.regs regX))) (FB + 2) (c.data.mem (c.data.regs regX + 1)) := by
  simp [finGlue, splitCode, store3Code, exec, RAMData.set, Function.update,
    RAMBinOp.eval, regFp, regHp, regSt, regX, regC, regT, regOut, regLen]

theorem finGlue_safe (w FB : Nat) (c : RAMCfg numRegs) (h1 : Fits w (FB + 2))
    (h2 : Fits w (c.data.regs regX + 1)) : SafeAll w (finGlue FB) c := by
  simp [finGlue, splitCode, store3Code, SafeAll, Prims.Safe, exec, RAMData.set, Function.update,
    RAMBinOp.eval, regFp, regSt, regX, regC, regT, regOut, regLen]
  exact ⟨fits_mono (by omega) h1, by simpa [regX] using h2, fits_mono (by omega) h1,
    fits_mono (by omega) h1, fits_mono (by omega) h1, h1⟩

theorem upd2_apply (m : Nat → Nat) (a b hp : Nat) :
    Function.update (Function.update m hp a) (hp + 1) b hp = a ∧
    Function.update (Function.update m hp a) (hp + 1) b (hp + 1) = b ∧
    ∀ z, z < hp → Function.update (Function.update m hp a) (hp + 1) b z = m z := by
  refine ⟨?_, Function.update_self .., fun z hz => ?_⟩ <;>
    (simp only [Function.update_apply]; split_ifs <;> first | rfl | omega)

@[expose] def preLoadCode (dst : Nat) : List (RAMInstr numRegs) :=
  [.const regC dst, .bin .add regC regFp regC, .load regC regC, .load regOut regC,
    .const regT 1, .bin .add regC regC regT, .load regC regC, .load regLen regC,
    .bin .add regC regC regT, .load regSt regC,
    .copy regX regHp, .store regHp regOut, .bin .add regHp regHp regT,
    .store regHp regLen, .bin .add regHp regHp regT]

theorem preLoadCode_exec (dst : Nat) (c : RAMCfg numRegs) :
    let p := c.data.mem (c.data.regs regFp + dst)
    let q := c.data.mem (p + 1)
    let hp := c.data.regs regHp
    (execs (preLoadCode dst) c).data.regs regX = hp ∧
    (execs (preLoadCode dst) c).data.regs regSt = c.data.mem (q + 1) ∧
    (execs (preLoadCode dst) c).data.regs regHp = hp + 2 ∧
    (execs (preLoadCode dst) c).data.regs regFp = c.data.regs regFp ∧
    (execs (preLoadCode dst) c).data.mem =
      Function.update (Function.update c.data.mem hp (c.data.mem p)) (hp + 1) (c.data.mem q) := by
  simp [preLoadCode, exec, RAMData.set, Function.update, RAMBinOp.eval, regFp, regHp,
    regSt, regX, regC, regT, regOut, regLen]

theorem preLoadCode_safe (w dst : Nat) (c : RAMCfg numRegs) (h1 : Fits w dst)
    (h2 : Fits w (c.data.regs regFp + dst))
    (hp : c.data.mem (c.data.regs regFp + dst) ≤ c.data.regs regHp)
    (hq : c.data.mem (c.data.mem (c.data.regs regFp + dst) + 1) ≤ c.data.regs regHp)
    (hhp : Fits w (c.data.regs regHp + 2)) : SafeAll w (preLoadCode dst) c := by
  have f1 : Fits w 1 := fits_mono (by omega) hhp
  have fp1 : Fits w (c.data.mem (c.data.regs regFp + dst) + 1) := fits_mono (by omega) hhp
  have fq1 : Fits w (c.data.mem (c.data.mem (c.data.regs regFp + dst) + 1) + 1) := fits_mono (by omega) hhp
  have fhp1 : Fits w (c.data.regs regHp + 1) := fits_mono (by omega) hhp
  simp [preLoadCode, SafeAll, Prims.Safe, exec, RAMData.set, Function.update,
    RAMBinOp.eval, regFp, regHp, regSt, regX, regC, regT, regOut, regLen]
  exact ⟨h1, by simpa [regFp] using h2, f1, by simpa [regFp] using fp1,
    by simpa [regFp] using fq1, by simpa [regHp] using fhp1, by simpa [regHp] using hhp⟩

end Helpers

/-! ## 2b. In-place 1-bit stage-1 tag pack/shift -/

section Shift1Words

@[expose] def shift1Step (w : Nat) (b : Bool) (u : Nat) : Nat :=
  (if b then 1 else 0) ||| ((u &&& ((1 <<< (w - 1)) - 1)) <<< 1)

@[expose] def shift1Words (w : Nat) : Bool → List Nat → List Nat
  | b, [] => [if b then 1 else 0]
  | b, u :: us => shift1Step w b u :: shift1Words w (u.testBit (w - 1)) us

@[expose] def shift1List (w : Nat) : List Nat → List Nat
  | [] => []
  | w0 :: ws => shift1Words w (w0.testBit 0) ws

theorem shift1Words_length (w : Nat) (b : Bool) : ∀ ws : List Nat, (shift1Words w b ws).length = ws.length + 1
  | [] => rfl
  | _ :: us => by simp [shift1Words, shift1Words_length w _ us]

theorem shift1List_length (w : Nat) : ∀ ws : List Nat, (shift1List w ws).length = ws.length
  | [] => rfl
  | _ :: ws => by simp [shift1List, shift1Words_length]

theorem wordBits_shift1_base {w : Nat} (hw : 0 < w) (b : Bool) :
    wordBits w (if b then 1 else 0) = b :: List.replicate (w - 1) false := by
  apply List.ext_getElem (by simp [wordBits]; omega)
  rintro (_ | j) _ _ <;> cases b <;> simp [wordBits, Nat.testBit_succ]

theorem testBit_mask_wm1 (w j : Nat) (hj : j < w - 1) :
    (((1 <<< (w - 1)) - 1)).testBit j = true := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hmod : (2 ^ (w - 1) - 1) % 2 ^ (j + 1) = 2 ^ (j + 1) - 1 := by
    obtain ⟨d, hd⟩ : ∃ d, w - 1 = (j + 1) + d := ⟨w - 1 - (j + 1), by omega⟩
    have hpos := Nat.two_pow_pos d; have h1 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
    rw [hd, Nat.pow_add, show 2 ^ (j + 1) * 2 ^ d - 1 = 2 ^ (j + 1) * (2 ^ d - 1) + (2 ^ (j + 1) - 1) by
      zify [h1, hpos, Nat.mul_pos (Nat.two_pow_pos (j + 1)) hpos]; ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.two_pow_pos (j + 1); omega)]
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.mod_mul_right_div_self,
    show 2 ^ j * 2 = 2 ^ (j + 1) by rw [Nat.pow_succ], hmod,
    show (2 ^ (j + 1) - 1) / 2 ^ j = 1 from by have := Nat.two_pow_pos j; rw [Nat.pow_succ]; exact Nat.div_eq_of_lt_le (by omega) (by omega)]
  rfl

theorem wordBits_shift1Step {w : Nat} (hw : 0 < w) (b : Bool) (u : Nat) :
    wordBits w (shift1Step w b u) ++ [u.testBit (w - 1)] = b :: wordBits w u := by
  apply List.ext_getElem (by simp [wordBits])
  rintro (_ | j) h1 _
  · rw [List.getElem_append_left (by simp [wordBits]; omega)]
    cases b <;> simp [wordBits, shift1Step, Nat.testBit_or, Nat.testBit_shiftLeft]
  · by_cases hj : j + 1 < w
    · rw [List.getElem_append_left (by simp [wordBits]; omega)]
      have hjb : (if b then 1 else 0).testBit (j + 1) = false := by cases b <;> simp [Nat.testBit_succ]
      simp only [wordBits, List.getElem_ofFn, shift1Step, Nat.testBit_or, hjb, Bool.false_or,
        Nat.testBit_shiftLeft, show 1 ≤ j + 1 by omega, decide_true, Bool.true_and,
        Nat.add_sub_cancel, Nat.testBit_and, testBit_mask_wm1 w j (by omega), Bool.and_true, List.getElem_cons_succ]
    · have hjw : j + 1 = w := by simp [wordBits] at h1; omega
      subst hjw; rw [List.getElem_append_right (by simp [wordBits])]
      simp only [List.getElem_singleton, List.getElem_cons_succ, wordBits, List.getElem_ofFn, Nat.add_sub_cancel]

theorem shift1Words_flatMap {w : Nat} (hw : 0 < w) :
    ∀ (b : Bool) (ws : List Nat),
      (shift1Words w b ws).flatMap (wordBits w) =
        (b :: ws.flatMap (wordBits w)) ++ List.replicate (w - 1) false
  | b, [] => by simp [shift1Words, wordBits_shift1_base hw]
  | b, u :: us => by
      simp only [shift1Words, List.flatMap_cons, shift1Words_flatMap hw (u.testBit (w - 1)) us]
      have := wordBits_shift1Step hw b u
      calc wordBits w (shift1Step w b u) ++ ((u.testBit (w - 1) :: us.flatMap (wordBits w)) ++ List.replicate (w - 1) false)
          = (wordBits w (shift1Step w b u) ++ [u.testBit (w - 1)]) ++ us.flatMap (wordBits w) ++ List.replicate (w - 1) false := by simp [List.append_assoc]
        _ = _ := by rw [this]; simp [List.append_assoc]

theorem shift1List_flatMap_of_prefix {w : Nat} (hw : 0 < w) {ws : List Nat} {b : Bool} {payload : List Bool}
    (h : ws.flatMap (wordBits w) = wordBits w (if b then 1 else 0) ++ payload) :
    (shift1List w ws).flatMap (wordBits w) = b :: (payload ++ List.replicate (w - 1) false) := by
  rcases ws with _ | ⟨w0, ws_p⟩
  · have := congrArg List.length h; simp [wordBits] at this; omega
  · simp only [List.flatMap_cons] at h
    obtain ⟨hw0, hpay⟩ := List.append_inj h (by simp [wordBits])
    have hb0 : w0.testBit 0 = b := by
      have h0 := congrArg (fun l => l[0]?) hw0; rw [wordBits_shift1_base hw] at h0
      rw [show (wordBits w w0)[0]? = some (w0.testBit 0) by unfold wordBits; rw [List.getElem?_eq_getElem (by simp; omega)]; simp] at h0
      simpa using h0
    simp only [shift1List, hb0, shift1Words_flatMap hw, hpay, List.cons_append]

theorem and_one_eq_testBit (x : Nat) : x &&& 1 = if x.testBit 0 then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.testBit_zero]; simp only [decide_eq_true_eq]; split_ifs <;> omega

theorem and_pow_shiftRight (u k : Nat) : (u &&& (1 <<< k)) >>> k = if u.testBit k then 1 else 0 := by
  apply Nat.eq_of_testBit_eq; rintro (_ | j) <;>
    rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft]
  · cases u.testBit k <;> simp
  · rw [decide_eq_true (by omega : k ≤ k + (j + 1)), Bool.true_and, show k + (j + 1) - k = j + 1 by omega]
    cases u.testBit k <;> simp [Nat.testBit_succ]

theorem shift1Step_lt_two_pow {w : Nat} (hw : 0 < w) (b : Bool) (u : Nat) : Fits w (shift1Step w b u) := by
  unfold Fits shift1Step; apply Nat.or_lt_two_pow
  · cases b
    · exact Nat.two_pow_pos w
    · exact Nat.one_lt_two_pow (by omega)
  · have hle : u &&& ((1 <<< (w - 1)) - 1) ≤ (1 <<< (w - 1)) - 1 := Nat.and_le_right
    simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_one] at hle ⊢
    have hp : 2 ^ w = 2 ^ (w - 1) * 2 := by conv_lhs => rw [show w = (w - 1) + 1 by omega, Nat.pow_succ]
    have := Nat.two_pow_pos (w - 1); omega

@[expose] def carryAt (w : Nat) : Bool → List Nat → Nat → Bool
  | b, _, 0 => b
  | b, [], _ + 1 => b
  | _, u :: us, t + 1 => carryAt w (u.testBit (w - 1)) us t

theorem shift1Words_take_succ (w : Nat) :
    ∀ (b : Bool) (ws : List Nat) (t : Nat) (ht : t < ws.length),
      (shift1Words w b ws).take (t + 1) =
        (shift1Words w b ws).take t ++ [shift1Step w (carryAt w b ws t) ws[t]] ∧
      carryAt w b ws (t + 1) = ws[t].testBit (w - 1)
  | _, [], _, ht => by simp at ht
  | b, u :: us, 0, _ => by simp [shift1Words, carryAt]
  | b, u :: us, t + 1, ht => by
      obtain ⟨ih1, ih2⟩ := shift1Words_take_succ w (u.testBit (w - 1)) us t (by simp at ht; omega)
      exact ⟨by simp only [shift1Words, List.take_succ_cons, carryAt, List.getElem_cons_succ, ih1, List.cons_append],
        by simpa [carryAt] using ih2⟩

theorem shift1Words_snoc_last (w : Nat) :
    ∀ (b : Bool) (ws : List Nat),
      (shift1Words w b ws).take ws.length ++ [if carryAt w b ws ws.length then 1 else 0] = shift1Words w b ws
  | _, [] => by simp [shift1Words, carryAt]
  | _, u :: us => by simp [shift1Words, carryAt, shift1Words_snoc_last w (u.testBit (w - 1)) us]

theorem writeWords_overwrite (m : Nat → Nat) (a : Nat) (ws₁ ws₂ : List Nat) (hlen : ws₁.length ≤ ws₂.length) :
    writeWords (writeWords m a ws₁) a ws₂ = writeWords m a ws₂ := by
  funext i; unfold writeWords; split_ifs <;> first | rfl | omega

end Shift1Words

section Shift1Code

open Computational.Proofs.WordRAM.RamLib.Run (InR)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds spec_branch)
open Computational.Proofs.WordRAM.Compile.Shift1Det (DetB det_of det_straight det_loop det_vac
  writeWords_snoc writeWords_nil writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP SmallF)

abbrev sR2 : Fin numRegs := ⟨2, by decide⟩
abbrev sR6 : Fin numRegs := ⟨6, by decide⟩
abbrev sR7 : Fin numRegs := ⟨7, by decide⟩
abbrev sR8 : Fin numRegs := ⟨8, by decide⟩
abbrev sR9 : Fin numRegs := ⟨9, by decide⟩
abbrev sR10 : Fin numRegs := ⟨10, by decide⟩
abbrev sR11 : Fin numRegs := ⟨11, by decide⟩

@[expose] def shift1Prologue (w : Nat) : List (RAMInstr numRegs) :=
  [.const sR7 1, .const sR8 (w - 1), .bin .shiftLeft sR9 sR7 sR8, .bin .sub sR10 sR9 sR7,
   .copy sR2 regHp, .load regT sR2, .bin .and regT regT sR7, .bin .add regX sR2 sR7]

@[expose] def shift1Body : List (RAMInstr numRegs) :=
  [.load sR6 regX, .bin .and sR11 sR6 sR10, .bin .shiftLeft sR11 sR11 sR7,
   .bin .or sR11 regT sR11, .store sR2 sR11, .bin .and regT sR6 sR9,
   .bin .shiftRight regT regT sR8, .copy sR2 regX, .bin .add regX regX sR7]

@[expose] def shift1Loop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq regX regC) (oL + shift1Body.length + 2) :: shift1Body ++ [.jump oL]

@[expose] def shift1Code (w o : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq regHp regC) (o + 21) :: shift1Prologue w ++ shift1Loop (o + 9) ++ [.store sR2 regT]

@[simp] theorem shift1Prologue_length (w : Nat) : (shift1Prologue w).length = 8 := rfl
@[simp] theorem shift1Body_length : shift1Body.length = 9 := rfl
@[simp] theorem shift1Loop_length (oL : Nat) : (shift1Loop oL).length = 11 := rfl
@[simp] theorem shift1Code_length (w o : Nat) : (shift1Code w o).length = 21 := rfl

theorem sp_shift1Code {N w o : Nat} (hw : w ≤ N) (ho : o + 21 ≤ N) : SmallP N (shift1Code w o) := by
  simp only [shift1Code, shift1Prologue, shift1Loop, shift1Body, SmallP, SmallF,
    List.cons_append, List.nil_append, List.length_cons, List.length_nil, true_and, and_true]; omega

theorem shift1Prologue_exec (w : Nat) (c : RAMCfg numRegs) :
    let c' := execs (shift1Prologue w) c
    c'.data.regs regHp = c.data.regs regHp ∧ c'.data.regs regFp = c.data.regs regFp ∧
    c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regOut = c.data.regs regOut ∧
    c'.data.regs regSt = c.data.regs regSt ∧ c'.data.regs sR2 = c.data.regs regHp ∧
    c'.data.regs regX = c.data.regs regHp + 1 ∧
    c'.data.regs regT = (c.data.mem (c.data.regs regHp) &&& 1) ∧
    c'.data.regs sR7 = 1 ∧ c'.data.regs sR8 = w - 1 ∧
    c'.data.regs sR9 = 1 <<< (w - 1) ∧ c'.data.regs sR10 = (1 <<< (w - 1)) - 1 ∧
    c'.data.mem = c.data.mem := by
  simp [shift1Prologue, exec, RAMData.set, Function.update, RAMBinOp.eval,
    regHp, regFp, regC, regOut, regSt, regX, regT, sR2, sR7, sR8, sR9, sR10]

theorem shift1Prologue_safe {w : Nat} (hw : 0 < w) (c : RAMCfg numRegs)
    (hfit : Fits w (c.data.regs regHp + 1)) : SafeAll w (shift1Prologue w) c := by
  have h1 : Fits w 1 := Nat.one_lt_two_pow (by omega)
  have hsh : Fits w (1 <<< (w - 1)) := by
    unfold Fits; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega)
  simp [shift1Prologue, SafeAll, Prims.Safe, exec, RAMData.set, Function.update,
    RAMBinOp.eval, regHp, regX, regT, sR2, sR7, sR8, sR9, sR10]
  exact ⟨h1, lt_of_le_of_lt (Nat.sub_le w 1) Nat.lt_two_pow_self, hsh, fits_mono (Nat.sub_le _ _) hsh,
    by simpa [regHp] using fits_mono Nat.and_le_right h1, by simpa [regHp] using hfit⟩

theorem shift1Body_exec {w : Nat} (b : Bool) (c : RAMCfg numRegs)
    (hT : c.data.regs regT = if b then 1 else 0)
    (h7 : c.data.regs sR7 = 1) (h8 : c.data.regs sR8 = w - 1)
    (h9 : c.data.regs sR9 = 1 <<< (w - 1)) (h10 : c.data.regs sR10 = (1 <<< (w - 1)) - 1) :
    let u := c.data.mem (c.data.regs regX)
    let c' := execs shift1Body c
    c'.data.regs regHp = c.data.regs regHp ∧ c'.data.regs regFp = c.data.regs regFp ∧
    c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regOut = c.data.regs regOut ∧
    c'.data.regs regSt = c.data.regs regSt ∧ c'.data.regs sR2 = c.data.regs regX ∧
    c'.data.regs regX = c.data.regs regX + 1 ∧
    c'.data.regs regT = (if u.testBit (w - 1) then 1 else 0) ∧
    c'.data.regs sR7 = 1 ∧ c'.data.regs sR8 = w - 1 ∧
    c'.data.regs sR9 = 1 <<< (w - 1) ∧ c'.data.regs sR10 = (1 <<< (w - 1)) - 1 ∧
    c'.data.mem = Function.update c.data.mem (c.data.regs sR2) (shift1Step w b u) := by
  have hT' : c.data.regs ⟨5, by decide⟩ = if b then 1 else 0 := hT
  simp [shift1Body, exec, RAMData.set, Function.update, RAMBinOp.eval, shift1Step,
    and_pow_shiftRight, hT', h7, h8, h9, h10, regHp, regFp, regC, regOut, regSt, regX, regT,
    sR2, sR6, sR7, sR8, sR9, sR10, sR11]; rfl

theorem shift1Body_safe {w : Nat} (hw : 0 < w) (b : Bool) (c : RAMCfg numRegs)
    (hT : c.data.regs regT = if b then 1 else 0)
    (h7 : c.data.regs sR7 = 1) (h8 : c.data.regs sR8 = w - 1)
    (h9 : c.data.regs sR9 = 1 <<< (w - 1)) (h10 : c.data.regs sR10 = (1 <<< (w - 1)) - 1)
    (hfit : Fits w (c.data.regs regX + 1)) : SafeAll w shift1Body c := by
  have hT' : c.data.regs ⟨5, by decide⟩ = if b then 1 else 0 := hT
  let u := c.data.mem (c.data.regs regX)
  have hsh : Fits w (1 <<< (w - 1)) := by
    unfold Fits; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega)
  have hshl1 : Fits w ((u &&& ((1 <<< (w - 1)) - 1)) <<< 1) := by
    have hle : u &&& ((1 <<< (w - 1)) - 1) ≤ (1 <<< (w - 1)) - 1 := Nat.and_le_right
    unfold Fits; simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_one] at hle ⊢
    have hp : 2 ^ w = 2 ^ (w - 1) * 2 := by conv_lhs => rw [show w = (w - 1) + 1 by omega, Nat.pow_succ]
    have := Nat.two_pow_pos (w - 1); omega
  have hshr2 : Fits w ((u &&& (1 <<< (w - 1))) >>> (w - 1)) := by
    rw [and_pow_shiftRight]
    cases u.testBit (w - 1)
    · exact Nat.two_pow_pos w
    · exact Nat.one_lt_two_pow (by omega)
  simp [shift1Body, SafeAll, Prims.Safe, exec, RAMData.set, Function.update,
    RAMBinOp.eval, hT', h7, h8, h9, h10, regX, regT, sR2, sR6, sR7, sR8, sR9, sR10, sR11]
  exact ⟨by simpa [u, regX] using fits_mono (le_trans Nat.and_le_right (Nat.sub_le _ _)) hsh,
    by simpa [u, regX] using hshl1, by simpa [u, shift1Step, regX] using shift1Step_lt_two_pow hw b u,
    by simpa [u, regX] using fits_mono Nat.and_le_right hsh, by simpa [u, regX] using hshr2, by simpa [regX] using hfit⟩

@[expose] def Shift1LoopInv (w hp : Nat) (b0 : Bool) (ws_p : List Nat) (m_in : Nat → Nat)
    (fp0 out0 st0 : Nat) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  let K := ws_p.length; let t := K - k
  k ≤ K ∧ c.data.regs regHp = hp ∧ c.data.regs regFp = fp0 ∧ c.data.regs regC = hp + K + 1 ∧
  c.data.regs regOut = out0 ∧ c.data.regs regSt = st0 ∧ c.data.regs sR2 = hp + t ∧
  c.data.regs regX = hp + t + 1 ∧ c.data.regs regT = (if carryAt w b0 ws_p t then 1 else 0) ∧
  c.data.regs sR7 = 1 ∧ c.data.regs sR8 = w - 1 ∧ c.data.regs sR9 = 1 <<< (w - 1) ∧
  c.data.regs sR10 = (1 <<< (w - 1)) - 1 ∧
  c.data.mem = writeWords m_in hp ((shift1Words w b0 ws_p).take t)

section Shift1Spec

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

theorem shift1Loop_det {w : Nat} (hw : 0 < w) {M : RAMMacros} {p : RAMProgram numRegs} (oL : Nat)
    (hb : BlockAt p oL (shift1Loop oL)) (hp : Nat) (b0 : Bool) (ws_p : List Nat)
    (m_in : Nat → Nat) (fp0 out0 st0 : Nat)
    (hm_in : ∀ j (hj : j < ws_p.length), m_in (hp + 1 + j) = ws_p[j])
    (hfit : Fits w (hp + ws_p.length + 1)) :
    ∃ g, DetB (spec := spec) w M p oL 11
      (Shift1LoopInv w hp b0 ws_p m_in fp0 out0 st0 ws_p.length) g
      (fun _ c' => Shift1LoopInv w hp b0 ws_p m_in fp0 out0 st0 0 c') (ws_p.length * 11 + 1) := by
  have hb' : BlockAt p oL (.branch (.eq regX regC) (oL + shift1Body.length + 2) :: (shift1Body ++ [.jump oL])) := by
    simpa [shift1Loop] using hb
  refine ⟨_, det_loop (spec := spec) (w := w) (M := M) (p := p) (.eq regX regC)
    (Shift1LoopInv w hp b0 ws_p m_in fp0 out0 st0) (gB := execs shift1Body)
    (by blk_get hb') (by blk_get hb' [shift1Body_length])
    (fun _ _ _ h => by simpa [Shift1LoopInv, goto] using h)
    (fun _ _ ⟨_, _, _, hC, _, _, _, hX, _⟩ => by simp [condHolds, hX, hC])
    (fun _ _ _ ⟨hk, _, _, hC, _, _, _, hX, _⟩ => by simp only [condHolds, hX, hC, decide_eq_false_iff_not]; omega)
    (fun k => (det_straight (spec := spec) (w := w) (M := M) (p := p) shift1Body (oL + 1) (by blk_get hb')).mono'
      (fun c ⟨hk, _, _, _, _, _, _, hX, hT, h7, h8, h9, h10, _⟩ =>
        shift1Body_safe hw _ c hT h7 h8 h9 h10 (hX ▸ fits_mono (by omega) hfit))
      (fun c _ ⟨hk, hHp, hFp, hC, hOut, hSt, hR2, hX, hT, h7, h8, h9, h10, hmem⟩ _ => by
        set t := ws_p.length - (k + 1)
        have ht : t < ws_p.length := by omega
        have hKt : ws_p.length - k = t + 1 := by omega
        obtain ⟨eHp, eFp, eC, eOut, eSt, eR2, eX, eT, e7, e8, e9, e10, emem⟩ := shift1Body_exec _ c hT h7 h8 h9 h10
        have hlen_take : ((shift1Words w b0 ws_p).take t).length = t := by rw [List.length_take, shift1Words_length]; omega
        have hu : c.data.mem (c.data.regs regX) = ws_p[t] := by
          rw [hX, hmem, writeWords_out _ _ _ _ (Or.inr (by rw [hlen_take]; omega)), show hp + t + 1 = hp + 1 + t by omega]
          exact hm_in t ht
        obtain ⟨htake_s, hcarry_s⟩ := shift1Words_take_succ w b0 ws_p t ht
        refine ⟨by omega, eHp.trans hHp, eFp.trans hFp, eC.trans hC, eOut.trans hOut, eSt.trans hSt,
          by rw [eR2, hX, hKt]; omega, by rw [eX, hX, hKt]; omega, by rw [eT, hu, hKt, hcarry_s],
          e7, e8, e9, e10, ?_⟩
        rw [emem, hu, hR2, hmem, show hp + t = hp + ((shift1Words w b0 ws_p).take t).length by rw [hlen_take],
          writeWords_snoc, hKt, htake_s]) le_rfl) ws_p.length⟩

@[expose] def Shift1PreV (w tS : Nat) (q : (Nat → Nat) × List Nat) (c : RAMCfg numRegs) : Prop :=
  q.2.length ≤ tS ∧ c.data.mem = writeWords q.1 (c.data.regs regHp) q.2 ∧
  c.data.regs regC = c.data.regs regHp + q.2.length ∧ Fits w (c.data.regs regHp + tS)

@[expose] def Shift1PostV (w : Nat) (q : (Nat → Nat) × List Nat) (c c' : RAMCfg numRegs) : Prop :=
  c'.data.mem = writeWords q.1 (c.data.regs regHp) (shift1List w q.2) ∧
  c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regHp = c.data.regs regHp ∧
  c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regOut = c.data.regs regOut ∧
  c'.data.regs regSt = c.data.regs regSt

theorem shift1Code_spec_one {w : Nat} (hw : 0 < w) {M : RAMMacros} {p : RAMProgram numRegs}
    (o tS : Nat) (hb : BlockAt p o (shift1Code w o)) (q : (Nat → Nat) × List Nat) :
    ∃ g : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := spec) w M p o 21 (Shift1PreV w tS q) (Shift1PostV w q) (11 * tS + 1)
        (fun c => pure (some (g c))) := by
  have h0 : BlockAt p o (.branch (.eq regHp regC) (o + 21) :: (shift1Prologue w ++ shift1Loop (o + 9) ++ [.store sR2 regT])) := by
    simpa [shift1Code, List.append_assoc] using hb
  have hbrS := spec_branch (spec := spec) (w := w) (M := M) (p := p) (.eq regHp regC) (o + 21) (by blk_get h0) (by omega)
  rcases q with ⟨m0, _ | ⟨w0, ws_p⟩⟩
  · have hcnd : ∀ c, Shift1PreV w tS (m0, []) c → condHolds c (.eq regHp regC) = true := fun c hP => by
      simp [condHolds, hP.2.2.1]
    refine ⟨fun c => goto c (o + 21), (((hbrS.mono (Pre' := fun c => c.pc = o ∧ Shift1PreV w tS (m0, []) c)
      (fun _ h => h.1) (fun _ _ _ h => h) le_rfl).widen (lo := o) (hi := o + 21) ⟨le_rfl, by omega⟩
      (fun c _ ⟨_, hP⟩ h => by rw [h, hcnd c hP]; simp [InR])).congr_f
      (fun c ⟨_, hP⟩ => by simp [hcnd c hP])).mono (fun _ h => h) ?_ (by omega)⟩
    rintro c c' ⟨_, hP⟩ h; rw [hcnd c hP] at h; simp only [↓reduceIte] at h; subst h
    simp [Shift1PostV, shift1List, goto, hP.2.1]
  · refine blockSpec_choose (V := Nat × Nat × Nat × Nat)
      (Pre := fun ⟨hp, fp0, out0, st0⟩ c => Shift1PreV w tS (m0, w0 :: ws_p) c ∧
        c.data.regs regHp = hp ∧ c.data.regs regFp = fp0 ∧ c.data.regs regOut = out0 ∧ c.data.regs regSt = st0)
      (Post := fun _ c c' => Shift1PostV w (m0, w0 :: ws_p) c c') (fun ⟨hp, fp0, out0, st0⟩ => ?_) |>.imp fun g hg =>
        block_mono hg (fun _ _ h => ⟨⟨_, _, _, _⟩, h, rfl, rfl, rfl, rfl⟩)
          (fun _ _ _ h _ h' => h' ⟨_, _, _, _⟩ ⟨h, rfl, rfl, rfl, rfl⟩) le_rfl
    by_cases hpre_ok : (w0 :: ws_p).length ≤ tS ∧ Fits w (hp + tS)
    · obtain ⟨hlen_le, hFhp⟩ := hpre_ok
      set m_in := writeWords m0 hp (w0 :: ws_p) with hm_in_def; set b0 := w0.testBit 0
      have hfit1 : Fits w (hp + ws_p.length + 1) := fits_mono (by simp at hlen_le; omega) hFhp
      let Pre0 : RAMCfg numRegs → Prop := fun c => Shift1PreV w tS (m0, w0 :: ws_p) c ∧
        c.data.regs regHp = hp ∧ c.data.regs regFp = fp0 ∧ c.data.regs regOut = out0 ∧ c.data.regs regSt = st0
      have hcnd : ∀ c, Pre0 c → condHolds c (.eq regHp regC) = false := fun c hP => by
        simp only [condHolds, hP.1.2.2.1, List.length_cons, decide_eq_false_iff_not]; omega
      have hB0 : DetB (spec := spec) w M p o 1 Pre0 (fun c => goto c (o + 1)) (fun c c' => Pre0 c ∧ c'.data = c.data) 1 :=
        det_of (((hbrS.mono (Pre' := fun c => c.pc = o ∧ Pre0 c) (fun _ h => h.1) (fun _ _ _ h => h) le_rfl).congr_f
          (fun c ⟨_, hP⟩ => by simp [hcnd c hP])).mono (fun _ h => h)
          (fun c _ ⟨_, hP⟩ h => by rw [hcnd c hP] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; subst h; exact ⟨rfl, hP, rfl⟩) le_rfl)
      have hB1 := (det_straight (spec := spec) (w := w) (M := M) (p := p) (shift1Prologue w) (o + 1) (by blk_get h0)).mono'
        (Pre' := Pre0) (Q' := fun _ c' => Shift1LoopInv w hp b0 ws_p m_in fp0 out0 st0 ws_p.length c') (t' := 8)
        (fun c ⟨_, rHp, _⟩ => shift1Prologue_safe hw c (rHp ▸ fits_mono (by omega) hfit1))
        (fun c _ ⟨⟨_, hmem, hC, _⟩, rHp, rFp, rOut, rSt⟩ _ => by
          obtain ⟨eHp, eFp, eC, eOut, eSt, eR2, eX, eT, e7, e8, e9, e10, emem⟩ := shift1Prologue_exec w c
          dsimp only at hmem hC; rw [rHp] at hmem hC eHp eR2 eX eT
          rw [← hm_in_def] at hmem; rw [hmem, show m_in hp = w0 by simp [hm_in_def, writeWords], and_one_eq_testBit] at eT
          exact ⟨le_rfl, eHp, eFp.trans rFp, by rw [eC, hC]; simp; omega, eOut.trans rOut, eSt.trans rSt,
            by simpa using eR2, by simpa using eX, by simpa [carryAt, b0] using eT, e7, e8, e9, e10,
            by rw [emem, hmem, Nat.sub_self, List.take_zero, writeWords_nil]⟩) le_rfl
      obtain ⟨_, hB2⟩ := shift1Loop_det (spec := spec) hw (M := M) (p := p) (o + 9) (by blk_get h0 [shift1Prologue])
        hp b0 ws_p m_in fp0 out0 st0
        (fun j hj => by have := writeWords_in m0 hp (w0 :: ws_p) (j + 1) (by simp; omega); simpa [m_in, Nat.add_assoc, Nat.add_comm 1 j] using this) hfit1
      have hB3 := (det_straight (spec := spec) (w := w) (M := M) (p := p) [.store sR2 regT] (o + 20)
        (by blk_get h0 [shift1Prologue, shift1Loop_length])).mono'
        (Pre' := Shift1LoopInv w hp b0 ws_p m_in fp0 out0 st0 0)
        (Q' := fun _ c'' => c''.data.mem = writeWords m0 hp (shift1List w (w0 :: ws_p)) ∧
          c''.data.regs regC = hp + (w0 :: ws_p).length ∧ c''.data.regs regHp = hp ∧
          c''.data.regs regFp = fp0 ∧ c''.data.regs regOut = out0 ∧ c''.data.regs regSt = st0)
        (t' := 1) (fun _ _ => by simp [SafeAll, Prims.Safe])
        (fun c _ ⟨_, iHp, iFp, iC, iOut, iSt, iR2, _, iT, _, _, _, _, imem⟩ _ => by
          simp only [Nat.sub_zero] at iR2 iT imem
          have hlen_take : ((shift1Words w b0 ws_p).take ws_p.length).length = ws_p.length := by
            rw [List.length_take, shift1Words_length]; omega
          simp only [Prims.execs_cons, Prims.execs_nil, exec, iR2, iT, imem]
          exact ⟨by rw [show hp + ws_p.length = hp + ((shift1Words w b0 ws_p).take ws_p.length).length by rw [hlen_take],
              writeWords_snoc, shift1Words_snoc_last, hm_in_def, writeWords_overwrite _ _ _ _ (by simp [shift1Words_length]), shift1List],
            by rw [iC]; simp; omega, iHp, iFp, iOut, iSt⟩) le_rfl
      have hB01 := Shift1Det.det_seq hB0 hB1 (fun _ _ _ ⟨hP, hd⟩ => by simpa [Pre0, Shift1PreV, hd] using hP)
      have hB0123 := Shift1Det.det_seq (Shift1Det.det_seq hB01 hB2 fun _ _ _ h => h.2) hB3 (fun _ _ _ h => h.2)
      exact ⟨_, block_mono hB0123 (fun _ _ h => h)
        (fun _ _ _ ⟨⟨_, _, hC, _⟩, rHp, rFp, rOut, rSt⟩ _ ⟨_, _, hm', hC', hHp', hFp', hOut', hSt'⟩ =>
          ⟨rHp ▸ hm', hC'.trans (hC.trans (by rw [rHp])).symm, hHp'.trans rHp.symm, hFp'.trans rFp.symm,
            hOut'.trans rOut.symm, hSt'.trans rSt.symm⟩) (by simp at hlen_le; omega)⟩
    · refine ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) o 21 (11 * tS + 1) id
        (Shift1PostV w (m0, w0 :: ws_p))).mono (fun c ⟨hpc, hP, rHp, _⟩ => ⟨hpc, ?_⟩)
        (fun _ _ _ h => ⟨h.1, h.2.2⟩) le_rfl⟩
      unfold Shift1PreV at hP; rw [rHp] at hP; exact hpre_ok ⟨hP.1, hP.2.2.2⟩

theorem shift1Code_spec {w : Nat} (hw : 0 < w) {M : RAMMacros} {p : RAMProgram numRegs}
    (o o' tS : Nat) (ho : o' = o) (hb : BlockAt p o (shift1Code w o')) :
    ∃ g : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := spec) w M p o 21 (fun c => ∃ q, Shift1PreV w tS q c)
        (fun c c' => ∀ q, Shift1PreV w tS q c → Shift1PostV w q c c') (11 * tS + 1)
        (fun c => pure (some (g c))) := by
  subst o'; exact blockSpec_choose (shift1Code_spec_one hw o tS hb)

@[expose] def Shift1Out {S : Sig} (w : Nat) {t : Ty S} (Out : List Bool → t.denote → Prop)
    (bs : List Bool) (v : t.denote) : Prop :=
  ∃ ws : List Nat, Out (ws.flatMap (wordBits w)) v ∧ bs = (shift1List w ws).flatMap (wordBits w)

theorem serShift1Halt_spec_serOKP_gen {S : Sig} (w : Nat) (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (p : RAMProgram numRegs)
    (o lS HB Hmax tS tSH_cap : Nat) (t : Ty S) (P : t.denote → Prop)
    (Out : List Bool → t.denote → Prop) (K : Nat → Nat)
    (hpre : BlockAt p o serPreCode)
    (hser : SerOKP (spec := spec) w M enc p (o + 2) lS HB Hmax tS t P Out)
    (hsh : BlockAt p (o + (2 + lS)) (shift1Code w (o + 2 + lS)))
    (hpost : BlockAt p (o + (2 + lS + 21)) (serPostCode w))
    (hK_sum : ∀ tS' hw', tS' + hw' ≤ tS → (tS' + 11 * K hw' + 6) + hw' ≤ tSH_cap)
    (hK_le : ∀ hw', hw' ≤ tS → K hw' ≤ tS)
    (hK : ∀ hw' v ws, P v → ws.length ≤ hw' → Out ((ws : List Nat).flatMap (wordBits w)) v → ws.length ≤ K hw') :
    ∃ (tSH hw' : Nat) (g : RAMCfg numRegs → RAMCfg numRegs),
      tSH + hw' ≤ tSH_cap ∧
      BlockSpec (spec := spec) w M p o (2 + lS + 21 + 3)
        (fun c => ∃ v, P v ∧ SerHaltPre w enc HB Hmax tS t v c)
        (fun c c' => ∀ v, P v → SerHaltPre w enc HB Hmax tS t v c →
          SerHaltPost w hw' (Shift1Out w Out) v c c') tSH (fun c => pure (some (g c))) := by
  obtain ⟨tS', hw', hsum, hser⟩ := hser
  obtain ⟨g, hg⟩ : ∃ g : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := spec) w M p o (2 + lS + 21 + 3)
        (fun c => ∃ vp : { v : t.denote // P v }, SerHaltPre w enc HB Hmax tS t vp.1 c)
        (fun c c' => ∀ vp : { v : t.denote // P v }, SerHaltPre w enc HB Hmax tS t vp.1 c →
          SerHaltPost w hw' (Shift1Out w Out) vp.1 c c') (tS' + 11 * K hw' + 6)
        (fun c => pure (some (g c))) := by
    refine blockSpec_choose (V := { v : t.denote // P v }) fun ⟨v, hvP⟩ => ?_
    obtain ⟨gS, hS⟩ := hser v hvP
    have h12 := det_seq (block_mono (straight_spec (spec := spec) w M p serPreCode o hpre)
        (Pre' := SerHaltPre w enc HB Hmax tS t v) (fun c _ _ => serPreCode_safe w c) (fun _ _ _ _ _ h => h) le_rfl) hS
      (fun c _ ⟨hr, hb, hH, hF, _⟩ _ _ => by
        obtain ⟨_, e2, e3, _, _, e6, e7⟩ := serPreCode_exec c
        exact ⟨by rw [e3, e6, e7]; exact hr, by rw [e2, e3], e3 ▸ hb, e3 ▸ hH, hF⟩)
    obtain ⟨gSh, hSh⟩ := shift1Code_spec (spec := spec) hw (M := M) (p := p) (o + (2 + lS)) (o + 2 + lS) (K hw') (by omega) hsh
    have mkPre : ∀ c, SerHaltPre w enc HB Hmax tS t v c → ∀ ws, Out (ws.flatMap (wordBits w)) v → ws.length ≤ hw' →
        (gS (execs serPreCode c)).data.mem = writeWords (execs serPreCode c).data.mem ((execs serPreCode c).data.regs regOut) ws →
        (gS (execs serPreCode c)).data.regs regC = (execs serPreCode c).data.regs regOut + ws.length →
        (gS (execs serPreCode c)).data.regs regHp = (execs serPreCode c).data.regs regHp →
        Shift1PreV w (K hw') (c.data.mem, ws) (gS (execs serPreCode c)) := fun c ⟨_, _, _, hF, _⟩ ws hOw hl hm hC hHp => by
      obtain ⟨e1, _, e3, _, _, _, e7⟩ := serPreCode_exec c; have := hK_le hw' (by omega)
      exact ⟨hK hw' v ws hvP hl hOw, by rw [hm, hHp, e1, e3, e7], by rw [hC, hHp, e1, e3], by rw [hHp, e3]; exact fits_mono (by omega) hF⟩
    have h123 := det_seq h12 hSh fun c _ hSH _ ⟨_, _, ws, hOw, hl, hm, hC, hHp, _⟩ => ⟨_, mkPre c hSH ws hOw hl hm hC hHp⟩
    have h1234 := det_seq h123 (straight_spec (spec := spec) w M p (serPostCode w) (o + (2 + lS + 21)) hpost)
      (fun c _ hSH _ ⟨⟨_, _, ws, hOw, hl, hm, hC, hHp, _, hO, _⟩, _, hShP⟩ => by
        obtain ⟨e1, e2, _, _, _, _, _⟩ := serPreCode_exec c
        obtain ⟨_, sC, _, _, sO, _⟩ := hShP _ (mkPre c hSH ws hOw hl hm hC hHp)
        have hd : (gSh (gS (execs serPreCode c))).data.regs regC - (gSh (gS (execs serPreCode c))).data.regs regOut = ws.length := by
          rw [sC, sO, hC, hO, e1, e2]; omega
        exact serPostCode_safe w _ (by rw [hd]; have := hSH.2.2.2.1; simp only [Fits] at this ⊢; omega) Nat.lt_two_pow_self
          (by rw [hd]; exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : ws.length ≤ tS)) hSH.2.2.2.2))
    refine ⟨_, block_mono h1234 (fun _ _ h => h) ?_ (by simp [serPreCode, serPostCode]; omega)⟩
    rintro c c'' - hSH - ⟨⟨⟨_, _, ws, hOut, hl, hm, hC, hHp, hFp, hO, hSt⟩, _, hShP⟩, rfl, _⟩
    have hH := hSH.2.2.1; have hF := hSH.2.2.2.1
    obtain ⟨e1, e2, e3, e4, e5, _, _⟩ := serPreCode_exec c
    obtain ⟨smem, sC, sHp, sFp, sO, sSt⟩ := hShP _ (mkPre c hSH ws hOut hl hm hC hHp)
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := serPostCode_exec w (gSh (gS (execs serPreCode c)))
    have hd : (gSh (gS (execs serPreCode c))).data.regs regC - (gSh (gS (execs serPreCode c))).data.regs regOut = ws.length := by
      rw [sC, sO, hC, hO, e1, e2]; omega
    rw [hd] at f1
    exact ⟨⟨ws, hOut, by simp only [haltOut]; rw [f1, f2, f6, smem, sO, hO, e1, hHp, e3, ← shift1List_length w ws, unpackWords_writeWords hw]⟩,
      by rw [f1, f2, sO, hO, e1, wordsFor_mul hw]; simp only [Fits] at hF ⊢; omega,
      by rw [f3, sHp, hHp, e3], by rw [f4, sFp, hFp, e4], by rw [f5, sSt, hSt, e5],
      fun a ha => by rw [f6, smem, hHp, e3]; exact writeWords_out _ _ _ _ (Or.inl ha),
      by rw [f1, wordsFor_mul hw]; exact hl⟩
  exact ⟨tS' + 11 * K hw' + 6, hw', g, hK_sum tS' hw' hsum,
    block_mono hg (fun _ _ ⟨v, hvP, hSH⟩ => ⟨⟨v, hvP⟩, hSH⟩) (fun _ _ _ _ _ hpost' v hvP hSH => hpost' ⟨v, hvP⟩ hSH) le_rfl⟩

theorem serShift1Halt_spec_serOKP {S : Sig} (w : Nat) (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (p : RAMProgram numRegs) (o lS HB Hmax tS : Nat)
    (t : Ty S) (P : t.denote → Prop) (Out : List Bool → t.denote → Prop)
    (hpre : BlockAt p o serPreCode)
    (hser : SerOKP (spec := spec) w M enc p (o + 2) lS HB Hmax tS t P Out)
    (hsh : BlockAt p (o + (2 + lS)) (shift1Code w (o + 2 + lS)))
    (hpost : BlockAt p (o + (2 + lS + 21)) (serPostCode w)) :
    ∃ (tSH hw' : Nat) (g : RAMCfg numRegs → RAMCfg numRegs),
      tSH + hw' ≤ 12 * tS + 6 ∧
      BlockSpec (spec := spec) w M p o (2 + lS + 21 + 3)
        (fun c => ∃ v, P v ∧ SerHaltPre w enc HB Hmax tS t v c)
        (fun c c' => ∀ v, P v → SerHaltPre w enc HB Hmax tS t v c →
          SerHaltPost w hw' (Shift1Out w Out) v c c') tSH (fun c => pure (some (g c))) :=
  serShift1Halt_spec_serOKP_gen w hw M enc p o lS HB Hmax tS (12 * tS + 6) t P Out id
    hpre hser hsh hpost (fun _ _ h => by dsimp only [id]; omega) (fun _ h => h) (fun _ _ _ _ hl _ => hl)

end Shift1Spec

theorem desSerOK_glue_shift1V_gen {S : Sig} {ι : Type} {T : OracleSpec ι}
    {I : ReductionDsl.Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (pc : PhaseCode) (body : RAMProgram numRegs) (lB tB : Nat)
    (lD lS HB Hm tD tS tSH_cap : Nat) {Qt St : Ty S} (des ser : RAMProgram numRegs)
    (glueS glueL : List (RAMInstr numRegs)) (hb : Nat) (K : Nat → Nat)
    (hlD : des.length = lD) (hlS : ser.length = lS) (hlB : body.length = lB)
    (hpre : pc.pre = des ++ glueS)
    (hsuf : pc.suf = glueL ++ (serPreCode ++
      ((ser ++ shift1Code w (lD + glueS.length + lB + glueL.length + 2 + lS)) ++ serPostCode w)))
    (hptr : pc.ptr = regOut) (hlen : pc.len = regLen)
    (hw : 0 < w) (htP : tD + glueS.length ≤ pc.tPre) (htS : glueL.length + tSH_cap ≤ pc.tSuf)
    (InD : List Bool → Qt.denote → Prop)
    (hDes : DesOK (spec := wireSpec I) w M enc (phaseProg pc body) 0 lD HB tD Qt InD)
    (Out : List Bool → St.denote → Prop) (Pser : St.denote → Prop)
    (hser : SerOKP (spec := wireSpec I) w M enc (phaseProg pc body)
      (lD + glueS.length + lB + glueL.length + 2) lS HB Hm tS St Pser Out)
    (hK_sum : ∀ tS' hw', tS' + hw' ≤ tS → (tS' + 11 * K hw' + 6) + hw' ≤ tSH_cap)
    (hK_le : ∀ hw', hw' ≤ tS → K hw' ≤ tS)
    (hK : ∀ hw' v ws, Pser v → ws.length ≤ hw' → Out ((ws : List Nat).flatMap (wordBits w)) v → ws.length ≤ K hw')
    (snap : RAMSnapshot numRegs) (bs : List Bool) (c0 : RAMCfg numRegs)
    (hload : ramLoad w snap bs = some c0) (q : Qt.denote) (hq : InD bs q)
    (hDpre : DesPre w HB tD bs c0)
    {Γ : List (ReductionDsl.Ty S)} (ρ : Env Γ) {t : Ty S} {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop) (G : t.denote → Prop)
    (hmid : ∀ cD, DesPost w enc HB tD Qt q c0 cD →
      SafeAll w glueS cD ∧ FramePre w enc ρ pc.offs hb pc.dst pc.room tB (execs glueS cD) ∧
      ∀ v c', FrameDiscipline w enc t hb pc.dst pc.room tB (execs glueS cD) v c' → G v →
        SafeAll w glueL c' ∧ ∃ u, Pser u ∧ SerHaltPre w enc HB Hm tS St u (execs glueL c') ∧
          ∀ c'', Shift1Out w Out (haltOut w regOut regLen c'') u →
            c''.data.regs regHp = (execs glueL c').data.regs regHp →
            c''.data.regs regFp = (execs glueL c').data.regs regFp →
            c''.data.regs Computational.Proofs.WordRAM.Compile.Phase.regSt =
              (execs glueL c').data.regs Computational.Proofs.WordRAM.Compile.Phase.regSt →
            (∀ a, a < (execs glueL c').data.regs regHp → c''.data.mem a = (execs glueL c').data.mem a) →
            Rel (haltOut w regOut regLen c'', haltSnap w regOut regLen c'') (m v)) :
    DesSerOKV I w M enc pc (phaseProg pc body) lB tB snap bs t ρ m Rel G := by
  set P := phaseProg pc body with hPdef
  set oS := lD + glueS.length + lB + glueL.length with hoS
  have h0 : BlockAt P 0 (des ++ glueS ++ body ++ glueL ++ serPreCode ++ ser ++
      shift1Code w (oS + 2 + lS) ++ serPostCode w ++ [.halt pc.ptr pc.len]) := by
    rw [hPdef]; simp only [phaseProg, hpre, hsuf, hoS, List.append_assoc]; exact blockAt_whole _
  refine desSerOK_haltV w M enc pc body lB tB lD HB Hm tD tS tSH_cap des
    (serPreCode ++ ((ser ++ shift1Code w (oS + 2 + lS)) ++ serPostCode w)) glueS glueL hb
    hlD hlB hpre hsuf hptr hlen htP htS InD hDes (Shift1Out w Out) Pser ?_ snap bs c0 hload q hq
    hDpre ρ m Rel G hmid
  rw [show (serPreCode ++ ((ser ++ shift1Code w (oS + 2 + lS)) ++ serPostCode w)).length = 2 + lS + 21 + 3 by
    simp [hlS, serPreCode, serPostCode]; omega]
  exact serShift1Halt_spec_serOKP_gen (spec := wireSpec I) w hw M enc P oS lS HB Hm tS tSH_cap St
    Pser Out K (by blk_get h0) hser (by blk_get h0 [serPreCode])
    (by blk_get h0 [serPreCode, shift1Code_length]) hK_sum hK_le hK

end Shift1Code

/-! ## 3. Phase codes -/

section Codes

variable {S : Sig}

@[expose] def cdPC (cc : CodecCode S) (w FB dst room xMax lB : Nat) (Bt Ot : Ty S) : PhaseCode where
  pre := cc.des Bt 0 ++ stStoreCode FB
  suf := cdLoadCode dst ++ (serPreCode ++ (cc.ser Ot (cc.desLen Bt + 5 + lB + 4 + 2) ++ serPostCode w))
  ptr := regOut; len := regLen; offs := [0, 1]; dst := dst; room := room
  tPre := cc.tD + 5; tSuf := 4 + (cc.tS + 5); xMax := xMax

@[expose] def resPC (cc : CodecCode S) (w FB dst room xMax lB : Nat) (Yt Rt : Ty S) : PhaseCode where
  pre := cc.des Yt 0 ++ resGlue FB
  suf := pairLoadCode dst ++ (serPreCode ++ (cc.ser Rt (cc.desLen Yt + 11 + lB + 7 + 2) ++ serPostCode w))
  ptr := regOut; len := regLen; offs := [0, 1, 2]; dst := dst; room := room
  tPre := cc.tD + 11; tSuf := 7 + (cc.tS + 5); xMax := xMax

@[expose] def fin2PC (cc : CodecCode S) (w FB dst room xMax lB : Nat) (Bt Yt Ot : Ty S) : PhaseCode where
  pre := cc.des (.prod Bt Yt) 0 ++ finGlue FB
  suf := finLoadCode dst ++ (serPreCode ++ (cc.ser Ot (cc.desLen (.prod Bt Yt) + 11 + lB + 3 + 2) ++ serPostCode w))
  ptr := regOut; len := regLen; offs := [0, 1, 2]; dst := dst; room := room
  tPre := cc.tD + 11; tSuf := 3 + (cc.tS + 5); xMax := xMax

@[expose] def prePC (cc : CodecCode S) (w FB dst room xMax lB : Nat) (Qt Rt Ct : Ty S) : PhaseCode where
  pre := cc.des Qt 0 ++ stStoreCode FB
  suf := preLoadCode dst ++ (serPreCode ++ ((cc.ser (.sum Rt Ct) (cc.desLen Qt + 5 + lB + 15 + 2) ++
    shift1Code w (cc.desLen Qt + 5 + lB + 15 + 2 + cc.serLen (.sum Rt Ct))) ++ serPostCode w))
  ptr := regOut; len := regLen; offs := [0, 1]; dst := dst; room := room
  tPre := cc.tD + 5; tSuf := 15 + (12 * cc.tS + 6); xMax := xMax

section Caps

open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP SmallF smallP_append wideSum_of_smallP)
open Computational.Proofs.WordRAM.Compile.CodeSizePhase (sp_stStore sp_pairLoad sp_serPre sp_serPost sp_finLoad)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall PCCaps)

theorem sp_cdLoad {N dst : Nat} (hdst : dst ≤ N) : SmallP N (cdLoadCode dst) := by
  simp only [cdLoadCode, finLoadCode, SmallP, SmallF, List.cons_append, List.nil_append, true_and, and_true]; exact hdst

theorem sp_resGlue {N FB : Nat} (hFB : FB ≤ N) (h1 : 1 ≤ N) : SmallP N (resGlue FB) := by
  simp only [resGlue, splitCode, store3Code, SmallP, SmallF, List.cons_append, List.nil_append, true_and, and_true]; omega

theorem sp_finGlue {N FB : Nat} (hFB : FB ≤ N) (h1 : 1 ≤ N) : SmallP N (finGlue FB) := by
  simp only [finGlue, splitCode, store3Code, SmallP, SmallF, List.cons_append, List.nil_append, true_and, and_true]; omega

theorem sp_preLoad {N dst : Nat} (hdst : dst ≤ N) (h1 : 1 ≤ N) : SmallP N (preLoadCode dst) := by
  simp only [preLoadCode, SmallP, SmallF, true_and, and_true]; omega

private theorem pcCaps_of {N L : Nat} {pc : PhaseCode} (hN : 15 ≤ N)
    (hpre : SmallP N pc.pre) (hsuf : SmallP N pc.suf)
    (hlen : pc.pre.length + pc.suf.length ≤ L) (hoffs : ∀ o ∈ pc.offs, o ≤ N) : PCCaps N L pc :=
  ⟨hlen, by rw [wideSum_of_smallP hN hpre, wideSum_of_smallP hN hsuf], hoffs⟩

theorem cdPC_caps {N : Nat} (hN : 15 ≤ N) {cc : CodecCode S} (hc : CodecSmall cc N)
    {w FB dst room xMax lB : Nat} {Bt Ot : Ty S} (hw : w ≤ N) (hFB : FB ≤ N) (hdst : dst ≤ N)
    (hend : cc.desLen Bt + 5 + lB + 4 + 2 + cc.serLen Ot ≤ N) :
    PCCaps N (cc.desLen Bt + cc.serLen Ot + 14) (cdPC cc w FB dst room xMax lB Bt Ot) :=
  pcCaps_of hN (smallP_append.mpr ⟨hc.1 Bt 0 (by omega), sp_stStore hFB (by omega)⟩)
    (smallP_append.mpr ⟨sp_cdLoad hdst, smallP_append.mpr ⟨sp_serPre, smallP_append.mpr ⟨hc.2 Ot _ (by omega), sp_serPost hw⟩⟩⟩)
    (by simp only [cdPC, List.length_append, cc.des_length, cc.ser_length, stStoreCode, cdLoadCode, finLoadCode, serPreCode, serPostCode, List.length_cons, List.length_nil]; omega)
    (by simp only [cdPC, List.mem_cons, List.not_mem_nil, or_false]; omega)

theorem resPC_caps {N : Nat} (hN : 15 ≤ N) {cc : CodecCode S} (hc : CodecSmall cc N)
    {w FB dst room xMax lB : Nat} {Yt Rt : Ty S} (hw : w ≤ N) (hFB : FB ≤ N) (hdst : dst ≤ N)
    (hend : cc.desLen Yt + 11 + lB + 7 + 2 + cc.serLen Rt ≤ N) :
    PCCaps N (cc.desLen Yt + cc.serLen Rt + 23) (resPC cc w FB dst room xMax lB Yt Rt) :=
  pcCaps_of hN (smallP_append.mpr ⟨hc.1 Yt 0 (by omega), sp_resGlue hFB (by omega)⟩)
    (smallP_append.mpr ⟨sp_pairLoad hdst (by omega), smallP_append.mpr ⟨sp_serPre, smallP_append.mpr ⟨hc.2 Rt _ (by omega), sp_serPost hw⟩⟩⟩)
    (by simp only [resPC, List.length_append, cc.des_length, cc.ser_length, resGlue, splitCode, store3Code, pairLoadCode, serPreCode, serPostCode, List.length_cons, List.length_nil]; omega)
    (by simp only [resPC, List.mem_cons, List.not_mem_nil, or_false]; omega)

theorem fin2PC_caps {N : Nat} (hN : 15 ≤ N) {cc : CodecCode S} (hc : CodecSmall cc N)
    {w FB dst room xMax lB : Nat} {Bt Yt Ot : Ty S} (hw : w ≤ N) (hFB : FB ≤ N) (hdst : dst ≤ N)
    (hend : cc.desLen (.prod Bt Yt) + 11 + lB + 3 + 2 + cc.serLen Ot ≤ N) :
    PCCaps N (cc.desLen (.prod Bt Yt) + cc.serLen Ot + 19) (fin2PC cc w FB dst room xMax lB Bt Yt Ot) :=
  pcCaps_of hN (smallP_append.mpr ⟨hc.1 (.prod Bt Yt) 0 (by omega), sp_finGlue hFB (by omega)⟩)
    (smallP_append.mpr ⟨sp_finLoad hdst, smallP_append.mpr ⟨sp_serPre, smallP_append.mpr ⟨hc.2 Ot _ (by omega), sp_serPost hw⟩⟩⟩)
    (by simp only [fin2PC, List.length_append, cc.des_length, cc.ser_length, finGlue, splitCode, store3Code, finLoadCode, serPreCode, serPostCode, List.length_cons, List.length_nil]; omega)
    (by simp only [fin2PC, List.mem_cons, List.not_mem_nil, or_false]; omega)

theorem prePC_caps {N : Nat} (hN : 15 ≤ N) {cc : CodecCode S} (hc : CodecSmall cc N)
    {w FB dst room xMax lB : Nat} {Qt Rt Ct : Ty S} (hw : w ≤ N) (hFB : FB ≤ N) (hdst : dst ≤ N)
    (hend : cc.desLen Qt + 5 + lB + 15 + 2 + cc.serLen (.sum Rt Ct) + 21 ≤ N) :
    PCCaps N (cc.desLen Qt + cc.serLen (.sum Rt Ct) + 46) (prePC cc w FB dst room xMax lB Qt Rt Ct) :=
  pcCaps_of hN (smallP_append.mpr ⟨hc.1 Qt 0 (by omega), sp_stStore hFB (by omega)⟩)
    (smallP_append.mpr ⟨sp_preLoad hdst (by omega), smallP_append.mpr ⟨sp_serPre,
      smallP_append.mpr ⟨smallP_append.mpr ⟨hc.2 (.sum Rt Ct) _ (by omega), sp_shift1Code hw (by omega)⟩, sp_serPost hw⟩⟩⟩)
    (by simp only [prePC, List.length_append, cc.des_length, cc.ser_length, stStoreCode, preLoadCode, serPreCode, shift1Code_length, serPostCode, List.length_cons, List.length_nil]; omega)
    (by simp only [prePC, List.mem_cons, List.not_mem_nil, or_false]; omega)

end Caps

end Codes

/-! ## 4. Phase obligations -/

section Phases

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : ReductionDsl.Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

private theorem invN_load_desPre {w HB Δ Q tD tS k : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {σ : Ty S} {snap : RAMSnapshot numRegs} {s : σ.denote} {bs : List Bool}
    (hW : WidthOK w HB Δ Q tS) (hHB0 : 0 < HB) (hΔ : tD ≤ Δ) (hkQ : k ≤ Q)
    (hinv : InvN w enc HB Δ Q σ k snap s) (hin : InOK w HB bs) :
    Fits w (Hmax HB Δ Q) ∧ ramLoad w snap bs = some (loadCfg w snap bs) ∧
      DesPre w HB tD bs (loadCfg w snap bs) := by
  obtain ⟨_, hWH, _⟩ := hW; obtain ⟨hinv1, hinv2, _⟩ := hinv
  have hk1 : (Q - k + 1) * Δ + Δ ≤ (Q + 2) * Δ := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hHm : Hmax HB Δ Q = HB + (Q + 2) * Δ := rfl
  have hFm : Fits w (Hmax HB Δ Q) := fits_mono (by omega) hWH
  have hhp0 : (loadCfg w snap bs).data.regs regHp = snap.data.regs regHp := rfl
  exact ⟨hFm, ramLoad_eq w HB snap bs hin (fits_mono (by omega) hFm),
    ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, by rw [hhp0]; omega, by rw [hhp0]; exact fits_mono (by omega) hWH⟩⟩

private theorem stStore_framePre2 {w FB HB dst room tD tB Hm : Nat}
    {enc : (b : S.Base) → S.den b → List Bool} {σ Bt : Ty S}
    {snap : RAMSnapshot numRegs} {s : σ.denote} {bs : List Bool} {b : Bt.denote} {cD : RAMCfg numRegs}
    (hFm : Fits w Hm) (hL : LayoutOK FB HB dst room) (hin : InOK w HB bs)
    (hinv1 : HB ≤ snap.data.regs regHp) (hinv3 : Repr w enc HB (snap.data.regs regHp) snap.data.mem σ s (snap.data.regs regSt))
    (hD : DesPost w enc HB tD Bt b (loadCfg w snap bs) cD) (hLe : snap.data.regs regHp + tD + tB ≤ Hm) :
    let c1 := execs (stStoreCode FB) cD
    SafeAll w (stStoreCode FB) cD ∧ FramePre w enc (.cons s (.cons b .nil)) [0, 1] HB dst room tB c1 ∧
    c1.data.regs regFp = FB ∧ c1.data.regs regHp = cD.data.regs regHp ∧
    HB ≤ cD.data.regs regHp ∧ cD.data.regs regHp ≤ snap.data.regs regHp + tD ∧
    Repr w enc HB (cD.data.regs regHp) c1.data.mem σ s (c1.data.mem FB) := by
  obtain ⟨hdst, hHB0, hFB⟩ := hL
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := desStore_facts w enc FB HB tD Bt b (loadCfg w snap bs) hD (by omega)
  have hhp0 : (loadCfg w snap bs).data.regs regHp = snap.data.regs regHp := rfl
  have hst0 : (loadCfg w snap bs).data.regs regSt = snap.data.regs regSt := rfl
  rw [hhp0] at f3 f4 f8; rw [hst0] at f5 f6
  set c1 := execs (stStoreCode FB) cD
  have hs : Repr w enc HB (cD.data.regs regHp) c1.data.mem σ s (c1.data.mem FB) :=
    f6 ▸ Repr_transfer w enc (fun a ha1 ha2 => by
      rw [f8 a (by omega) (by omega) (by omega)]; exact writeWords_input_ge _ bs w a (by have := hin.2; omega)) (by omega) σ s _ hinv3
  refine ⟨stStoreCode_safe w FB cD (fits_mono (by omega) hFm), ?_, f1, f2, by omega, f4, hs⟩
  change Computational.Proofs.WordRAM.Compile.Interface.FrameRepr w enc HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp) _ [0, 1] ∧ _
  rw [f1, f2]
  exact ⟨⟨hs, f7, trivial⟩, fun o ho => by simp at ho; omega, hHB0, by omega, by omega, fits_mono (by omega) hFm,
    ⟨Computational.Proofs.WordRAM.Compile.Phase.Repr_valFitsW w enc _ _ _ σ s _ hs,
     Computational.Proofs.WordRAM.Compile.Phase.Repr_valFitsW w enc _ _ _ Bt b _ f7, trivial⟩⟩

private theorem framePre3_of_repr {w FB HB dst room tB Hm : Nat}
    {enc : (b : S.Base) → S.den b → List Bool} {t1 t2 t3 : Ty S}
    {v1 : t1.denote} {v2 : t2.denote} {v3 : t3.denote} {c1 : RAMCfg numRegs}
    (hFm : Fits w Hm) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (e1 : c1.data.regs regFp = FB) (hHB : HB ≤ c1.data.regs regHp) (hHp : c1.data.regs regHp + tB ≤ Hm)
    (r1 : Repr w enc HB (c1.data.regs regHp) c1.data.mem t1 v1 (c1.data.mem FB))
    (r2 : Repr w enc HB (c1.data.regs regHp) c1.data.mem t2 v2 (c1.data.mem (FB + 1)))
    (r3 : Repr w enc HB (c1.data.regs regHp) c1.data.mem t3 v3 (c1.data.mem (FB + 2))) :
    FramePre w enc (.cons v1 (.cons v2 (.cons v3 .nil))) [0, 1, 2] HB dst room tB c1 := by
  obtain ⟨_, hHB0, hFB⟩ := hL
  change Computational.Proofs.WordRAM.Compile.Interface.FrameRepr w enc HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp) _ [0, 1, 2] ∧ _
  rw [e1]
  exact ⟨⟨r1, r2, r3, trivial⟩, fun o ho => by simp at ho; omega, hHB0, by omega, hHB, fits_mono (by omega) hFm,
    ⟨Computational.Proofs.WordRAM.Compile.Phase.Repr_valFitsW w enc _ _ _ t1 v1 _ r1,
     Computational.Proofs.WordRAM.Compile.Phase.Repr_valFitsW w enc _ _ _ t2 v2 _ r2,
     Computational.Proofs.WordRAM.Compile.Phase.Repr_valFitsW w enc _ _ _ t3 v3 _ r3, trivial⟩⟩

theorem desSerOK_cdVR (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (cc : CodecCode S) (FB HB dst room Δ Q xMax lB tB : Nat) {σ Bt Ot : Ty S}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (InD : List Bool → Bt.denote → Prop) (RelO : List Bool → Ot.denote → Prop)
    (Out : List Bool → Ot.denote → Prop) (Pser : Ot.denote → Prop) (G : Ot.denote → Prop)
    (hPG : ∀ v, G v → Pser v)
    (hW : WidthOK w HB Δ Q cc.tS) (hL : LayoutOK FB HB dst room) (hΔ : cc.tD + tB ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc (phaseProg (cdPC cc w FB dst room xMax lB Bt Ot) body) 0 (cc.desLen Bt) HB cc.tD Bt InD)
    (hser : SerOKP (spec := wireSpec I) w M enc (phaseProg (cdPC cc w FB dst room xMax lB Bt Ot) body)
      (cc.desLen Bt + 5 + lB + 4 + 2) (cc.serLen Ot) HB (Hmax HB Δ Q) cc.tS Ot Pser Out)
    (hOut : ∀ bs r, G r → Out bs r → RelO bs r)
    (k k' : Nat) (hk : k' < k) (hkQ : k ≤ Q) (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : InvN w enc HB Δ Q σ k snap s) (bs : List Bool) (b : Bt.denote) (hin : InOK w HB bs) (hb : InD bs b) :
    DesSerOKV I w M enc (cdPC cc w FB dst room xMax lB Bt Ot)
      (phaseProg (cdPC cc w FB dst room xMax lB Bt Ot) body) lB tB snap bs Ot
      (.cons s (.cons b .nil) : Env [σ, Bt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Ot.denote) => RelO p.1 o ∧ InvN w enc HB Δ Q σ k' p.2 s) G := by
  have ⟨hw, hWH, hWS⟩ := hW; have ⟨hdst, hHB0, hFB⟩ := hL; have ⟨hinv1, hinv2, hinv3⟩ := hinv
  have hk1 : (Q - k + 1) * Δ + Δ ≤ (Q - k' + 1) * Δ := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hk2 : (Q - k' + 1) * Δ ≤ (Q + 2) * Δ := Nat.mul_le_mul_right _ (by omega)
  have hHm' : Hmax HB Δ Q = HB + (Q + 2) * Δ := rfl
  obtain ⟨hFm, hload, hDpre⟩ := invN_load_desPre (tD := cc.tD) hW hHB0 (by omega) hkQ hinv hin
  refine desSerOK_glueV w M enc _ body lB tB (cc.desLen Bt) (cc.serLen Ot) HB (Hmax HB Δ Q) cc.tD cc.tS
    (cc.des Bt 0) (cc.ser Ot _) (stStoreCode FB) (cdLoadCode dst) HB (cc.des_length _ _) (cc.ser_length _ _)
    hlB rfl rfl rfl rfl hw (by simp [cdPC, stStoreCode]) (by simp [cdPC, cdLoadCode, finLoadCode])
    InD hDes Out Pser hser snap bs _ hload b hb hDpre _ id _ G fun cD hD => ?_
  obtain ⟨hSf, hFP, e1, e2, hHBc, hDle, hs⟩ := stStore_framePre2 (tB := tB) hFm hL hin hinv1 hinv3 hD (by omega)
  refine ⟨hSf, hFP, fun v c' hv hG => ?_⟩
  obtain ⟨d1, d2, d3, d4, d5⟩ := hv; simp only [e1, e2, cdPC] at d1 d2 d3 d4 d5
  obtain ⟨g1, g2, g3, _, g5⟩ := cdLoadCode_exec dst c'
  refine ⟨cdLoadCode_safe w dst c' (fits_mono (by omega) hFm) (d1 ▸ fits_mono (by omega) hFm), v, hPG v hG,
    ⟨by rw [g1, g3, g5, d1]; exact d4, by rw [g3]; omega, by rw [g3]; omega, fits_mono (by omega) hWH, hWS⟩,
    fun c'' o1 o3 _ o5 o6 => ⟨hOut _ _ hG o1, ?_⟩⟩
  simp only [InvN, haltSnap]; rw [o3, g3, o5, g2, d1, d5 FB (by omega) (Or.inl (by omega))]
  exact ⟨by omega, by omega, Repr_stable w enc (fun a _ ha2 => by rw [o6 a (by rw [g3]; exact ha2), g5]) σ s _
    (Repr_transfer w enc (fun a _ ha2 => d5 a ha2 (Or.inr (by omega))) d2 σ s _ hs)⟩

theorem desSerOK_cdV (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (cc : CodecCode S) (FB HB dst room Δ Q xMax lB tB : Nat) {σ Bt Ot : Ty S}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (InD : List Bool → Bt.denote → Prop) (dec : List Bool → Ot.denote)
    (Out : List Bool → Ot.denote → Prop) (Pser : Ot.denote → Prop) (G : Ot.denote → Prop)
    (hPG : ∀ v, G v → Pser v)
    (hW : WidthOK w HB Δ Q cc.tS) (hL : LayoutOK FB HB dst room) (hΔ : cc.tD + tB ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc (phaseProg (cdPC cc w FB dst room xMax lB Bt Ot) body) 0 (cc.desLen Bt) HB cc.tD Bt InD)
    (hser : SerOKP (spec := wireSpec I) w M enc (phaseProg (cdPC cc w FB dst room xMax lB Bt Ot) body)
      (cc.desLen Bt + 5 + lB + 4 + 2) (cc.serLen Ot) HB (Hmax HB Δ Q) cc.tS Ot Pser Out)
    (hOut : ∀ bs r, G r → Out bs r → dec bs = r)
    (k k' : Nat) (hk : k' < k) (hkQ : k ≤ Q) (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : InvN w enc HB Δ Q σ k snap s) (bs : List Bool) (b : Bt.denote) (hin : InOK w HB bs) (hb : InD bs b) :
    DesSerOKV I w M enc (cdPC cc w FB dst room xMax lB Bt Ot)
      (phaseProg (cdPC cc w FB dst room xMax lB Bt Ot) body) lB tB snap bs Ot
      (.cons s (.cons b .nil) : Env [σ, Bt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Ot.denote) => dec p.1 = o ∧ InvN w enc HB Δ Q σ k' p.2 s) G :=
  desSerOK_cdVR w M enc cc FB HB dst room Δ Q xMax lB tB body hlB InD (fun bs o => dec bs = o)
    Out Pser G hPG hW hL hΔ hDes hser hOut k k' hk hkQ snap s hinv bs b hin hb

theorem desSerOK_resV (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (cc : CodecCode S) (FB HB dst room Δ Q xMax lB tB : Nat) {σ π Yt Rt : Ty S}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (InD : List Bool → Yt.denote → Prop) {β : Type} (rd : Rt.denote → β) (dec : List Bool → β)
    (Out : List Bool → Rt.denote → Prop) (Pser : Rt.denote → Prop)
    (G : (Ty.prod Rt σ).denote → Prop) (hPG : ∀ v, G v → Pser v.1)
    (hW : WidthOK w HB Δ Q cc.tS) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst) (hΔ : cc.tD + tB ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc (phaseProg (resPC cc w FB dst room xMax lB Yt Rt) body) 0 (cc.desLen Yt) HB cc.tD Yt InD)
    (hser : SerOKP (spec := wireSpec I) w M enc (phaseProg (resPC cc w FB dst room xMax lB Yt Rt) body)
      (cc.desLen Yt + 11 + lB + 7 + 2) (cc.serLen Rt) HB (Hmax HB Δ Q) cc.tS Rt Pser Out)
    (hOut : ∀ bs v, G v → Out bs v.1 → dec bs = rd v.1)
    (k k' : Nat) (hk : k' < k) (hkQ : k ≤ Q) (snap : RAMSnapshot numRegs) (pv : π.denote)
    (s : σ.denote) (hinv : InvN w enc HB Δ Q (.prod π σ) k snap (pv, s))
    (bs : List Bool) (y : Yt.denote) (hin : InOK w HB bs) (hy : InD bs y) :
    DesSerOKV I w M enc (resPC cc w FB dst room xMax lB Yt Rt)
      (phaseProg (resPC cc w FB dst room xMax lB Yt Rt) body) lB tB snap bs (.prod Rt σ)
      (.cons s (.cons pv (.cons y .nil)) : Env [σ, π, Yt]) (fun v => (rd v.1, v.2))
      (fun (p : List Bool × RAMSnapshot numRegs) (z : β × σ.denote) => dec p.1 = z.1 ∧ InvN w enc HB Δ Q σ k' p.2 z.2) G := by
  have ⟨hw, hWH, hWS⟩ := hW; have ⟨_, hHB0, hFB⟩ := hL; have ⟨hinv1, hinv2, hinv3⟩ := hinv
  have hk1 : (Q - k + 1) * Δ + Δ ≤ (Q - k' + 1) * Δ := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hk2 : (Q - k' + 1) * Δ ≤ (Q + 2) * Δ := Nat.mul_le_mul_right _ (by omega)
  have hHm' : Hmax HB Δ Q = HB + (Q + 2) * Δ := rfl
  obtain ⟨hFm, hload, hDpre⟩ := invN_load_desPre (tD := cc.tD) hW hHB0 (by omega) hkQ hinv hin
  refine desSerOK_glueV w M enc _ body lB tB (cc.desLen Yt) (cc.serLen Rt) HB (Hmax HB Δ Q) cc.tD cc.tS
    (cc.des Yt 0) (cc.ser Rt _) (resGlue FB) (pairLoadCode dst) HB (cc.des_length _ _) (cc.ser_length _ _)
    hlB rfl rfl rfl rfl hw (by simp [resPC, resGlue, splitCode, store3Code]) (by simp [resPC, pairLoadCode])
    InD hDes Out Pser hser snap bs _ hload y hy hDpre _ (t := .prod Rt σ) (fun v => (rd v.1, v.2)) _ G fun cD hD => ?_
  obtain ⟨hr, hD1, hD2, hDm, hDst⟩ := hD; obtain ⟨_, xp1, xp2, xpA, xpB⟩ := hinv3
  have hhp0 : (loadCfg w snap bs).data.regs regHp = snap.data.regs regHp := rfl
  have hst0 : (loadCfg w snap bs).data.regs regSt = snap.data.regs regSt := rfl
  rw [hhp0] at hD1 hD2 hDm; rw [hst0] at hDst
  have hmD : ∀ a, HB ≤ a → a < snap.data.regs regHp → cD.data.mem a = snap.data.mem a := fun a _ ha => by
    rw [hDm a ha]; exact writeWords_input_ge _ bs w a (by have := hin.2; omega)
  obtain ⟨e1, e2, e3⟩ := resGlue_exec FB cD
  rw [hDst, hmD _ (by omega) (by omega), hmD _ (by omega) (by omega)] at e3
  obtain ⟨u0, u1, u2, u3⟩ := upd3_apply cD.data.mem (snap.data.mem (snap.data.regs regSt + 1)) (snap.data.mem (snap.data.regs regSt)) (cD.data.regs regX) FB
  set c1 := execs (resGlue FB) cD
  have hag : AgreeOn HB (cD.data.regs regHp) cD.data.mem c1.data.mem := fun a ha1 _ => by rw [e3]; exact u3 a (Or.inr (by omega))
  have hag0 : AgreeOn HB (snap.data.regs regHp) snap.data.mem c1.data.mem := fun a ha1 ha2 => by
    rw [e3, u3 a (Or.inr (by omega))]; exact hmD a ha1 ha2
  refine ⟨resGlue_safe w FB cD (fits_mono (by omega) hFm) (hDst ▸ fits_mono (by omega) hFm),
    framePre3_of_repr hFm hL hdst e1 (by omega) (by omega)
      (by rw [e2, show c1.data.mem FB = snap.data.mem (snap.data.regs regSt + 1) by rw [e3]; exact u0]; exact Repr_transfer w enc hag0 hD1 σ s _ xpB)
      (by rw [e2, show c1.data.mem (FB + 1) = snap.data.mem (snap.data.regs regSt) by rw [e3]; exact u1]; exact Repr_transfer w enc hag0 hD1 π pv _ xpA)
      (by rw [e2, show c1.data.mem (FB + 2) = cD.data.regs regX by rw [e3]; exact u2]; exact Repr_stable w enc hag Yt y _ hr), fun v c' hv hG => ?_⟩
  obtain ⟨d1, d2, d3, d4, _⟩ := hv; simp only [e1, e2, resPC] at d1 d2 d3 d4
  obtain ⟨_, _, _, x3, x4⟩ := d4; obtain ⟨g1, g2, g3, _, g5⟩ := pairLoadCode_exec dst c'
  refine ⟨pairLoadCode_safe w dst c' (fits_mono (by omega) hFm) (d1 ▸ fits_mono (by omega) hFm) (d1 ▸ fits_mono (by omega) hFm),
    v.1, hPG v hG, ⟨by rw [g1, g3, g5, d1]; exact x3, by rw [g3]; omega, by rw [g3]; omega, fits_mono (by omega) hWH, hWS⟩,
    fun c'' o1 o3 _ o5 o6 => ⟨hOut _ _ hG o1, ?_⟩⟩
  simp only [InvN, haltSnap]; rw [o3, g3, o5, g2, d1]
  exact ⟨by omega, by omega, Repr_stable w enc (fun a _ ha => by rw [o6 a (by rw [g3]; exact ha), g5]) σ v.2 _ x4⟩

theorem desSerOK_fin2VR (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (cc : CodecCode S) (FB HB dst room Δ Q xMax lB tB : Nat) {σ Bt Yt Ot : Ty S}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (InD : List Bool → (Ty.prod Bt Yt).denote → Prop) (RelO : List Bool → Ot.denote → Prop)
    (Out : List Bool → Ot.denote → Prop) (Pser : Ot.denote → Prop) (G : Ot.denote → Prop)
    (hPG : ∀ v, G v → Pser v)
    (hW : WidthOK w HB Δ Q cc.tS) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst) (hΔ : cc.tD + tB ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc (phaseProg (fin2PC cc w FB dst room xMax lB Bt Yt Ot) body)
      0 (cc.desLen (.prod Bt Yt)) HB cc.tD (.prod Bt Yt) InD)
    (hser : SerOKP (spec := wireSpec I) w M enc (phaseProg (fin2PC cc w FB dst room xMax lB Bt Yt Ot) body)
      (cc.desLen (.prod Bt Yt) + 11 + lB + 3 + 2) (cc.serLen Ot) HB (Hmax HB Δ Q) cc.tS Ot Pser Out)
    (hOut : ∀ bs r, G r → Out bs r → RelO bs r)
    (k : Nat) (hkQ : k ≤ Q) (snap : RAMSnapshot numRegs) (s : σ.denote) (hinv : InvN w enc HB Δ Q σ k snap s)
    (bs : List Bool) (b : Bt.denote) (y : Yt.denote) (hin : InOK w HB bs) (hby : InD bs (b, y)) :
    DesSerOKV I w M enc (fin2PC cc w FB dst room xMax lB Bt Yt Ot)
      (phaseProg (fin2PC cc w FB dst room xMax lB Bt Yt Ot) body) lB tB snap bs Ot
      (.cons s (.cons b (.cons y .nil)) : Env [σ, Bt, Yt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Ot.denote) => RelO p.1 o) G := by
  have ⟨hw, hWH, hWS⟩ := hW; have ⟨_, hHB0, hFB⟩ := hL; have ⟨hinv1, hinv2, hinv3⟩ := hinv
  have hk1 : (Q - k + 1) * Δ + Δ ≤ (Q + 2) * Δ := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hHm' : Hmax HB Δ Q = HB + (Q + 2) * Δ := rfl
  obtain ⟨hFm, hload, hDpre⟩ := invN_load_desPre (tD := cc.tD) hW hHB0 (by omega) hkQ hinv hin
  refine desSerOK_glueV w M enc _ body lB tB (cc.desLen (.prod Bt Yt)) (cc.serLen Ot) HB (Hmax HB Δ Q)
    cc.tD cc.tS (cc.des (.prod Bt Yt) 0) (cc.ser Ot _) (finGlue FB) (finLoadCode dst) HB (cc.des_length _ _)
    (cc.ser_length _ _) hlB rfl rfl rfl rfl hw (by simp [fin2PC, finGlue, splitCode, store3Code])
    (by simp [fin2PC, finLoadCode]) InD hDes Out Pser hser snap bs _ hload (b, y) hby hDpre _
    (t := Ot) id _ G fun cD hD => ?_
  obtain ⟨hr, hD1, hD2, hDm, hDst⟩ := hD; obtain ⟨_, _, _, xrA, xrB⟩ := hr
  have hhp0 : (loadCfg w snap bs).data.regs regHp = snap.data.regs regHp := rfl
  have hst0 : (loadCfg w snap bs).data.regs regSt = snap.data.regs regSt := rfl
  rw [hhp0] at hD1 hD2 hDm; rw [hst0] at hDst
  obtain ⟨e1, e2, e3, e4⟩ := finGlue_exec FB cD; rw [hDst] at e3 e4
  obtain ⟨u0, u1, u2, u3⟩ := upd3_apply cD.data.mem (snap.data.regs regSt)
    (cD.data.mem (cD.data.regs regX)) (cD.data.mem (cD.data.regs regX + 1)) FB
  set c1 := execs (finGlue FB) cD
  have hag : AgreeOn HB (cD.data.regs regHp) cD.data.mem c1.data.mem := fun a ha1 _ => by rw [e4]; exact u3 a (Or.inr (by omega))
  have hag0 : AgreeOn HB (snap.data.regs regHp) snap.data.mem c1.data.mem := fun a ha1 ha2 => by
    rw [e4, u3 a (Or.inr (by omega)), hDm a ha2]; exact writeWords_input_ge _ bs w a (by have := hin.2; omega)
  refine ⟨finGlue_safe w FB cD (fits_mono (by omega) hFm) (fits_mono (by omega) hFm),
    framePre3_of_repr hFm hL hdst e1 (by omega) (by omega)
      (by rw [e2, show c1.data.mem FB = snap.data.regs regSt by rw [e4]; exact u0]; exact Repr_transfer w enc hag0 hD1 σ s _ hinv3)
      (by rw [e2, show c1.data.mem (FB + 1) = cD.data.mem (cD.data.regs regX) by rw [e4]; exact u1]; exact Repr_stable w enc hag Bt b _ xrA)
      (by rw [e2, show c1.data.mem (FB + 2) = cD.data.mem (cD.data.regs regX + 1) by rw [e4]; exact u2]; exact Repr_stable w enc hag Yt y _ xrB), fun v c' hv hG => ?_⟩
  obtain ⟨d1, d2, d3, d4, _⟩ := hv; simp only [e1, e2, fin2PC] at d1 d2 d3 d4
  obtain ⟨g1, _, g3, _, g5⟩ := finLoadCode_exec dst c'
  exact ⟨finLoadCode_safe w dst c' (fits_mono (by omega) hFm) (d1 ▸ fits_mono (by omega) hFm), v, hPG v hG,
    ⟨by rw [g1, g3, g5, d1]; exact d4, by rw [g3]; omega, by rw [g3]; omega, fits_mono (by omega) hWH, hWS⟩,
    fun _ o1 _ _ _ _ => hOut _ _ hG o1⟩

theorem desSerOK_fin2V (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (cc : CodecCode S) (FB HB dst room Δ Q xMax lB tB : Nat) {σ Bt Yt Ot : Ty S}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (InD : List Bool → (Ty.prod Bt Yt).denote → Prop) (dec : List Bool → Ot.denote)
    (Out : List Bool → Ot.denote → Prop) (Pser : Ot.denote → Prop) (G : Ot.denote → Prop)
    (hPG : ∀ v, G v → Pser v)
    (hW : WidthOK w HB Δ Q cc.tS) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst) (hΔ : cc.tD + tB ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc (phaseProg (fin2PC cc w FB dst room xMax lB Bt Yt Ot) body)
      0 (cc.desLen (.prod Bt Yt)) HB cc.tD (.prod Bt Yt) InD)
    (hser : SerOKP (spec := wireSpec I) w M enc (phaseProg (fin2PC cc w FB dst room xMax lB Bt Yt Ot) body)
      (cc.desLen (.prod Bt Yt) + 11 + lB + 3 + 2) (cc.serLen Ot) HB (Hmax HB Δ Q) cc.tS Ot Pser Out)
    (hOut : ∀ bs r, G r → Out bs r → dec bs = r)
    (k : Nat) (hkQ : k ≤ Q) (snap : RAMSnapshot numRegs) (s : σ.denote) (hinv : InvN w enc HB Δ Q σ k snap s)
    (bs : List Bool) (b : Bt.denote) (y : Yt.denote) (hin : InOK w HB bs) (hby : InD bs (b, y)) :
    DesSerOKV I w M enc (fin2PC cc w FB dst room xMax lB Bt Yt Ot)
      (phaseProg (fin2PC cc w FB dst room xMax lB Bt Yt Ot) body) lB tB snap bs Ot
      (.cons s (.cons b (.cons y .nil)) : Env [σ, Bt, Yt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Ot.denote) => dec p.1 = o) G :=
  desSerOK_fin2VR w M enc cc FB HB dst room Δ Q xMax lB tB body hlB InD (fun bs o => dec bs = o)
    Out Pser G hPG hW hL hdst hΔ hDes hser hOut k hkQ snap s hinv bs b y hin hby

theorem desSerOK_preV_gen (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (cc : CodecCode S) (FB HB dst room Δ Q lB tB tSH_cap : Nat) {σ π Qt Rt Ct : Ty S}
    (pc : PhaseCode) (body : RAMProgram numRegs) (K : Nat → Nat) (hlB : body.length = lB)
    (hpre : pc.pre = cc.des Qt 0 ++ stStoreCode FB)
    (hsuf : pc.suf = preLoadCode dst ++ (serPreCode ++
      ((cc.ser (.sum Rt Ct) (cc.desLen Qt + 5 + lB + 15 + 2) ++
        shift1Code w (cc.desLen Qt + 5 + lB + 15 + 2 + cc.serLen (.sum Rt Ct))) ++ serPostCode w)))
    (hptr : pc.ptr = regOut) (hlen : pc.len = regLen)
    (hoffs : pc.offs = [0, 1]) (hdst : pc.dst = dst) (hroom : pc.room = room)
    (htP : cc.tD + 5 ≤ pc.tPre) (htS : 15 + tSH_cap ≤ pc.tSuf)
    (InD : List Bool → Qt.denote → Prop) {β : Type} (rd : Rt.denote → β) (decR : List Bool → β)
    (RelC : List Bool → Ct.denote → Prop) (Out : List Bool → (Ty.sum Rt Ct).denote → Prop)
    (Pser : (Ty.sum Rt Ct).denote → Prop)
    (G : (Ty.sum (.prod Rt σ) (.prod Ct (.prod π σ))).denote → Prop)
    (hPGL : ∀ r s', G (.inl (r, s')) → Pser (.inl r))
    (hPGR : ∀ c pv s', G (.inr (c, pv, s')) → Pser (.inr c))
    (hW : WidthOK w HB Δ Q cc.tS) (hL : LayoutOK FB HB dst room) (hΔ : cc.tD + tB + 2 ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc (phaseProg pc body) 0 (cc.desLen Qt) HB cc.tD Qt InD)
    (hser : SerOKP (spec := wireSpec I) w M enc (phaseProg pc body)
      (cc.desLen Qt + 5 + lB + 15 + 2) (cc.serLen (.sum Rt Ct)) HB (Hmax HB Δ Q) cc.tS (.sum Rt Ct) Pser Out)
    (hK_sum : ∀ tS' hw', tS' + hw' ≤ cc.tS → (tS' + 11 * K hw' + 6) + hw' ≤ tSH_cap)
    (hK_le : ∀ hw', hw' ≤ cc.tS → K hw' ≤ cc.tS)
    (hK : ∀ hw' v ws, Pser v → ws.length ≤ hw' → Out ((ws : List Nat).flatMap (wordBits w)) v → ws.length ≤ K hw')
    (hOutL : ∀ bs r s', G (.inl (r, s')) → Out bs (.inl r) →
      ∃ resp, bs = wordBits w 0 ++ resp ∧ decR (resp ++ List.replicate (w - 1) false) = rd r)
    (hOutR : ∀ bs c pv s', G (.inr (c, pv, s')) → Out bs (.inr c) →
      ∃ chBits, bs = wordBits w 1 ++ chBits ∧ RelC (chBits ++ List.replicate (w - 1) false) c)
    (k k₁ k₂ : Nat) (hk₁ : k₁ < k) (hk₂ : k₂ < k) (hkQ : k ≤ Q)
    (snap : RAMSnapshot numRegs) (s : σ.denote) (hinv : InvN w enc HB Δ Q σ k snap s)
    (bs : List Bool) (q : Qt.denote) (hin : InOK w HB bs) (hq : InD bs q) :
    DesSerOKV I w M enc pc (phaseProg pc body) lB tB snap bs
      (.sum (.prod Rt σ) (.prod Ct (.prod π σ))) (.cons s (.cons q .nil) : Env [σ, Qt]) id
      (fun (p : List Bool × RAMSnapshot numRegs)
           (o : (Rt.denote × σ.denote) ⊕ (Ct.denote × π.denote × σ.denote)) =>
        match o with
        | .inl (v, s') => ∃ resp, p.1 = false :: resp ∧ decR resp = rd v ∧ InvN w enc HB Δ Q σ k₁ p.2 s'
        | .inr (c, pv, s') => ∃ chBits, p.1 = true :: chBits ∧ RelC chBits c ∧
            InvN w enc HB Δ Q (.prod π σ) k₂ p.2 (pv, s')) G := by
  have ⟨hw, hWH, hWS⟩ := hW; have ⟨hdstL, hHB0, hFB⟩ := hL; have ⟨hinv1, hinv2, hinv3⟩ := hinv
  have hk1a : (Q - k + 1) * Δ + Δ ≤ (Q - k₁ + 1) * Δ := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hk1b : (Q - k₁ + 1) * Δ ≤ (Q + 2) * Δ := Nat.mul_le_mul_right _ (by omega)
  have hk2a : (Q - k + 1) * Δ + Δ ≤ (Q - k₂ + 1) * Δ := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hk2b : (Q - k₂ + 1) * Δ ≤ (Q + 2) * Δ := Nat.mul_le_mul_right _ (by omega)
  have hHm' : Hmax HB Δ Q = HB + (Q + 2) * Δ := rfl
  obtain ⟨hFm, hload, hDpre⟩ := invN_load_desPre (tD := cc.tD) hW hHB0 (by omega) hkQ hinv hin
  refine desSerOK_glue_shift1V_gen w M enc pc body lB tB (cc.desLen Qt) (cc.serLen (.sum Rt Ct))
    HB (Hmax HB Δ Q) cc.tD cc.tS tSH_cap (cc.des Qt 0) (cc.ser (.sum Rt Ct) _) (stStoreCode FB)
    (preLoadCode dst) HB K (cc.des_length _ _) (cc.ser_length _ _) hlB hpre hsuf hptr hlen hw
    (by simp [stStoreCode]; exact htP) (by simp [preLoadCode]; exact htS) InD hDes Out Pser hser
    hK_sum hK_le hK snap bs _ hload q hq hDpre _ (t := .sum (.prod Rt σ) (.prod Ct (.prod π σ))) id _ G fun cD hD => ?_
  obtain ⟨hSf, hFP, e1, e2, hHBc, hDle, _⟩ := stStore_framePre2 (tB := tB) hFm hL hin hinv1 hinv3 hD (by omega)
  rw [hoffs, hdst, hroom]
  refine ⟨hSf, hFP, fun v c' hv hG => ?_⟩
  obtain ⟨d1, d2, d3, d4, _⟩ := hv; simp only [e1, e2] at d1 d2 d3 d4
  obtain ⟨g1, g2, g3, _, g5⟩ := preLoadCode_exec dst c'; rw [d1] at g2 g5
  set cL := execs (preLoadCode dst) c'
  obtain ⟨u0, u1, u2⟩ := upd2_apply c'.data.mem (c'.data.mem (c'.data.mem (FB + dst)))
    (c'.data.mem (c'.data.mem (c'.data.mem (FB + dst) + 1))) (c'.data.regs regHp)
  have hagL : AgreeOn HB (c'.data.regs regHp) c'.data.mem cL.data.mem := fun a _ ha => by rw [g5]; exact u2 a ha
  have mkInv : ∀ {St' : Ty S} {sv : St'.denote} {k' : Nat} {c'' : RAMCfg numRegs},
      c'.data.regs regHp + 2 ≤ HB + (Q - k' + 1) * Δ →
      Repr w enc HB (c'.data.regs regHp) c'.data.mem St' sv (c'.data.mem (c'.data.mem (c'.data.mem (FB + dst) + 1) + 1)) →
      c''.data.regs regHp = cL.data.regs regHp → c''.data.regs regSt = cL.data.regs regSt →
      (∀ a, a < cL.data.regs regHp → c''.data.mem a = cL.data.mem a) →
      InvN w enc HB Δ Q St' k' (haltSnap w regOut regLen c'') sv := fun {St' sv _ _} hk' hR o3 o5 o6 => by
    simp only [InvN, haltSnap]; rw [o3, g3, o5, g2]
    exact ⟨by omega, hk', Repr_stable w enc (fun a _ ha => o6 a (by rw [g3]; exact ha)) St' sv _
      (Repr_transfer w enc hagL (hp' := c'.data.regs regHp + 2) (by omega) St' sv _ hR)⟩
  have hL1 : cL.data.mem (c'.data.regs regHp + 1) = c'.data.mem (c'.data.mem (c'.data.mem (FB + dst) + 1)) := by rw [g5, u1]
  have mkSafe : c'.data.mem (FB + dst) + 2 ≤ c'.data.regs regHp →
      c'.data.mem (c'.data.mem (FB + dst) + 1) + 2 ≤ c'.data.regs regHp →
      SafeAll w (preLoadCode dst) c' := fun h1 h2 =>
    preLoadCode_safe w dst c' (fits_mono (by omega) hFm) (d1 ▸ fits_mono (by omega) hFm) (d1 ▸ by omega) (d1 ▸ by omega) (fits_mono (by omega) hFm)
  rcases v with ⟨r, s'⟩ | ⟨c, pv, s'⟩
  · obtain ⟨_, _, p1, ptag, _, _, q1, hrR, hsR⟩ := d4
    exact ⟨mkSafe p1 q1, .inl r, hPGL r s' hG,
      ⟨by rw [g1, g3]; exact ⟨by omega, by omega, le_rfl, by rw [g5, u0, ptag],
          by rw [hL1]; exact Repr_transfer w enc hagL (hp' := c'.data.regs regHp + 2) (by omega) Rt r _ hrR⟩,
        by rw [g3]; omega, by rw [g3]; omega, hWH, hWS⟩,
      fun _ ⟨ws, hOws, hbs_sh⟩ o3 _ o5 o6 => let ⟨resp, h1, h2⟩ := hOutL _ _ s' hG hOws
        ⟨resp ++ List.replicate (w - 1) false, hbs_sh.trans (shift1List_flatMap_of_prefix hw (b := false) h1), h2, mkInv (by omega) hsR o3 o5 o6⟩⟩
  · obtain ⟨_, _, p1, ptag, _, _, q1, hcR, hpsR⟩ := d4
    exact ⟨mkSafe p1 q1, .inr c, hPGR c pv s' hG,
      ⟨by rw [g1, g3]; exact ⟨by omega, by omega, le_rfl, by rw [g5, u0, ptag],
          by rw [hL1]; exact Repr_transfer w enc hagL (hp' := c'.data.regs regHp + 2) (by omega) Ct c _ hcR⟩,
        by rw [g3]; omega, by rw [g3]; omega, hWH, hWS⟩,
      fun _ ⟨ws, hOws, hbs_sh⟩ o3 _ o5 o6 => let ⟨chBits, h1, h2⟩ := hOutR _ _ pv s' hG hOws
        ⟨chBits ++ List.replicate (w - 1) false, hbs_sh.trans (shift1List_flatMap_of_prefix hw (b := true) h1), h2, mkInv (by omega) hpsR o3 o5 o6⟩⟩

theorem desSerOK_preV (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (cc : CodecCode S) (FB HB dst room Δ Q xMax lB tB : Nat) {σ π Qt Rt Ct : Ty S}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (InD : List Bool → Qt.denote → Prop) {β : Type} (rd : Rt.denote → β) (decR : List Bool → β)
    (decCh : List Bool → Ct.denote) (Out : List Bool → (Ty.sum Rt Ct).denote → Prop)
    (Pser : (Ty.sum Rt Ct).denote → Prop)
    (G : (Ty.sum (.prod Rt σ) (.prod Ct (.prod π σ))).denote → Prop)
    (hPGL : ∀ r s', G (.inl (r, s')) → Pser (.inl r))
    (hPGR : ∀ c pv s', G (.inr (c, pv, s')) → Pser (.inr c))
    (hW : WidthOK w HB Δ Q cc.tS) (hL : LayoutOK FB HB dst room) (hΔ : cc.tD + tB + 2 ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc (phaseProg (prePC cc w FB dst room xMax lB Qt Rt Ct) body) 0 (cc.desLen Qt) HB cc.tD Qt InD)
    (hser : SerOKP (spec := wireSpec I) w M enc (phaseProg (prePC cc w FB dst room xMax lB Qt Rt Ct) body)
      (cc.desLen Qt + 5 + lB + 15 + 2) (cc.serLen (.sum Rt Ct)) HB (Hmax HB Δ Q) cc.tS (.sum Rt Ct) Pser Out)
    (hOutL : ∀ bs r s', G (.inl (r, s')) → Out bs (.inl r) →
      ∃ resp, bs = wordBits w 0 ++ resp ∧ decR (resp ++ List.replicate (w - 1) false) = rd r)
    (hOutR : ∀ bs c pv s', G (.inr (c, pv, s')) → Out bs (.inr c) →
      ∃ chBits, bs = wordBits w 1 ++ chBits ∧ decCh (chBits ++ List.replicate (w - 1) false) = c)
    (k k₁ k₂ : Nat) (hk₁ : k₁ < k) (hk₂ : k₂ < k) (hkQ : k ≤ Q)
    (snap : RAMSnapshot numRegs) (s : σ.denote) (hinv : InvN w enc HB Δ Q σ k snap s)
    (bs : List Bool) (q : Qt.denote) (hin : InOK w HB bs) (hq : InD bs q) :
    DesSerOKV I w M enc (prePC cc w FB dst room xMax lB Qt Rt Ct)
      (phaseProg (prePC cc w FB dst room xMax lB Qt Rt Ct) body) lB tB snap bs
      (.sum (.prod Rt σ) (.prod Ct (.prod π σ))) (.cons s (.cons q .nil) : Env [σ, Qt]) id
      (fun (p : List Bool × RAMSnapshot numRegs)
           (o : (Rt.denote × σ.denote) ⊕ (Ct.denote × π.denote × σ.denote)) =>
        match o with
        | .inl (v, s') => ∃ resp, p.1 = false :: resp ∧ decR resp = rd v ∧ InvN w enc HB Δ Q σ k₁ p.2 s'
        | .inr (c, pv, s') => ∃ chBits, p.1 = true :: chBits ∧ decCh chBits = c ∧
            InvN w enc HB Δ Q (.prod π σ) k₂ p.2 (pv, s')) G :=
  desSerOK_preV_gen w M enc cc FB HB dst room Δ Q lB tB (12 * cc.tS + 6)
    (prePC cc w FB dst room xMax lB Qt Rt Ct) body id hlB rfl rfl rfl rfl rfl rfl rfl le_rfl le_rfl
    InD rd decR (fun bs c => decCh bs = c) Out Pser G hPGL hPGR hW hL hΔ hDes hser
    (fun _ _ h => by dsimp only [id]; omega) (fun _ h => h) (fun _ _ _ _ hl _ => hl) hOutL hOutR k k₁ k₂ hk₁ hk₂ hkQ
    snap s hinv bs q hin hq

end Phases

/-! ## 5. The compiled two-stage transducer with concrete codec phases -/

section Codec2

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

@[expose] def codecRC2 (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) (cc : CodecCode S)
    (FB HB dst xI xP xC xR xO xF : Nat) : RedCode2 where
  init := initPC cc w FB HB dst (compReq E EC R.init) xI (compLen E EC R.init) rIn aIn
  pre := prePC cc w FB dst (compReq E EC R.handlePre) xP (compLen E EC R.handlePre) C.Q C.R ch
  cd := cdPC cc w FB dst (compReq E EC R.chDone) xC (compLen E EC R.chDone) aOut ch
  res := resPC cc w FB dst (compReq E EC R.resume) xR (compLen E EC R.resume) rIn2 C.R
  post := handlePC cc w FB dst (compReq E EC R.handlePost) xO (compLen E EC R.handlePost) C.Q C.R
  fin := fin2PC cc w FB dst (compReq E EC R.finish) xF (compLen E EC R.finish) aOut rIn2 out

@[expose] def compileCodec2 (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) (cc : CodecCode S)
    (FB HB dst xI xP xC xR xO xF : Nat) : TwoStageRAMTransducer :=
  compileRed2 w E EC R (codecRC2 w E EC R cc FB HB dst xI xP xC xR xO xF)

abbrev Inv1N (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (HB Δ q₁ q₂ : Nat)
    (σ : Ty S) (n : Nat) (snap : RAMSnapshot numRegs) (s : σ.denote) : Prop :=
  InvN w enc HB Δ (q₁ + q₂ + 1) σ (n + q₂ + 1) snap s

abbrev Inv2N (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (HB Δ q₁ q₂ : Nat)
    (σ : Ty S) (n : Nat) (snap : RAMSnapshot numRegs) (s : σ.denote) : Prop :=
  InvN w enc HB Δ (q₁ + q₂ + 1) σ n snap s

abbrev InvPN (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (HB Δ q₁ q₂ : Nat)
    (π σ : Ty S) (snap : RAMSnapshot numRegs) (pv : π.denote) (s : σ.denote) : Prop :=
  InvN w enc HB Δ (q₁ + q₂ + 1) (.prod π σ) (q₂ + 1) snap (pv, s)

end Codec2

end Computational.Proofs.WordRAM.Compile.CompileCodec2
