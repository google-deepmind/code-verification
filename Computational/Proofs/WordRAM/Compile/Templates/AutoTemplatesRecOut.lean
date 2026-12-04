/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesIte -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordScan -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac

/-!
# Composable `RecOutSt` Micro-Template Combinators (`Templates/AutoTemplatesRecOut`)

Untrusted, proof-only, `std3`-axiom-clean `DetB` combinators shared across `EncodeSessionRecord*`:
- `RecOutSt` preservation for `const`, `ldScr`, `ldScr ++ const`, `stScr`, `const ++ stScr`,
  `incScr3`, `advXS`, and `rdBit`.
- One-call `iteCode` + `ldScr ++ const ++ iteCode` combinators (`recIteT`, `recIteF`,
  `recConstIteT`, `recConstIteF`, `recScrIteT`, `recScrIteF`) that eliminate `blockAt_split` +
  `ite_arms` + `det_param'` + `ite_true/false_det'` boilerplate.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesRecOut

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2
  u3 u4 u5)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length fits_64)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord (RecOutSt recOutSt_goto
  recOutSt_regOnly recOutSt_of_scr_keep KeepScr1 KeepScrAll ldScr stScr const32)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordEmit (ldScr_det stScr_det)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore (RegOnlyAvoid AvoidRegs
  blkSplit detSeqEx detLiftEx detMonoEx detParamWit)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesIte (iteTrue iteFalse iteArms)

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

abbrev recCoreRegs : List (Fin numRegs) := [regFp, regHp, xW, xMask, xB, xD, xP]

theorem recOutSt_of_mem_regs {fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {isB : Bool}
    {xs : List (BitVec 8)} {c c' : RAMCfg numRegs}
    (hR : RecOutSt w fp hp m0 q0 isB xs c)
    (hq : c'.queries = c.queries) (hm : c'.data.mem = c.data.mem)
    (hreg : ∀ r ∈ recCoreRegs, c'.data.regs r = c.data.regs r) :
    RecOutSt w fp hp m0 q0 isB xs c' := by
  obtain ⟨⟨hq0, hfp, hhp, hW, hM, hB, hD, hP, hlo, hbits, hinv⟩, hrem⟩ := hR
  exact ⟨⟨hq.trans hq0, (hreg regFp (by decide)).trans hfp, (hreg regHp (by decide)).trans hhp,
    (hreg xW (by decide)).trans hW, (hreg xMask (by decide)).trans hM,
    (hreg xB (by decide)).trans hB, (hreg xD (by decide)).trans hD,
    (hreg xP (by decide)).trans hP, by rw [hm]; exact hlo, by simpa only [hm] using hbits,
    by rw [hm]; exact hinv⟩, by rw [hm]; exact hrem⟩

theorem recOutSt_of_upd_scr {fp hp s v : Nat} {m0 : Nat → Nat} {q0 : Nat} {isB : Bool}
    {xs : List (BitVec 8)} {c c' : RAMCfg numRegs}
    (hR : RecOutSt w fp hp m0 q0 isB xs c) (hs1 : 1 ≤ s) (hs16 : s < 16)
    (hq : c'.queries = c.queries) (hm : c'.data.mem = Function.update c.data.mem (hp + s) v)
    (hreg : ∀ r ∈ recCoreRegs, c'.data.regs r = c.data.regs r) :
    RecOutSt w fp hp m0 q0 isB xs c' := by
  obtain ⟨⟨hq0, hfp, hhp, hW, hM, hB, hD, hP, hlo, hbits, hinv⟩, hrem⟩ := hR
  have hk : ∀ z, ¬(hp + 1 ≤ z ∧ z < hp + 16) → c'.data.mem z = c.data.mem z := fun z hz => by
    rw [hm, Function.update_of_ne (by omega)]
  exact ⟨⟨hq.trans hq0, (hreg regFp (by decide)).trans hfp, (hreg regHp (by decide)).trans hhp,
    (hreg xW (by decide)).trans hW, (hreg xMask (by decide)).trans hM,
    (hreg xB (by decide)).trans hB, (hreg xD (by decide)).trans hD,
    (hreg xP (by decide)).trans hP,
    fun x hx => (hk x (by omega)).trans (hlo x hx),
    fun i hi => by rw [← hbits i hi]; simp only [Computational.Proofs.WordRAM.Compile.Templates.BitStream.sb]; rw [hk _ (by generalize i / w = q; omega)],
    by rw [hk _ (by generalize _ / w = q; omega)]; exact hinv⟩,
    (hk _ (by unfold Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord.sRem; omega)).trans hrem⟩

theorem keepScr1_refl (hp : Nat) (c : RAMCfg numRegs) : KeepScr1 hp c c := fun _ _ _ => rfl

theorem keepScr1_trans {hp : Nat} {c1 c2 c3 : RAMCfg numRegs}
    (h12 : KeepScr1 hp c1 c2) (h23 : KeepScr1 hp c2 c3) : KeepScr1 hp c1 c3 :=
  fun k hk1 hk16 => (h23 k hk1 hk16).trans (h12 k hk1 hk16)

theorem keepScr1_of_mem_eq {hp : Nat} {c c' : RAMCfg numRegs}
    (hm : c'.data.mem = c.data.mem) : KeepScr1 hp c c' :=
  fun k _ _ => congrFun hm (hp + k)

/-- `[.const d v]` (`1` instr) preserving `RecOutSt` and memory (`d ∉ recCoreRegs`). -/
theorem recConst_det (o : Nat) (d : Fin numRegs) (v : Nat)
    (hb : BlockAt p o [.const d v])
    (fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hv : Fits w v) (hd : d ∉ recCoreRegs) :
    DetB (spec := spec) w M p o 1 (RecOutSt w fp hp m0 q0 isB xs) (execs [.const d v])
      (fun c c' => RecOutSt w fp hp m0 q0 isB xs c' ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs d = v ∧ ∀ i : Fin numRegs, i ≠ d → c'.data.regs i = c.data.regs i) 1 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const d v] o hb).mono'
    (fun _ _ => ⟨hv, trivial⟩)
    (fun c _ hR _ => by
      have hreg : ∀ i : Fin numRegs, i ≠ d → (execs [.const d v] c).data.regs i = c.data.regs i :=
        fun i hi => by simp only [execs_cons, execs_nil, exec, set_regs, Function.update_of_ne hi]
      exact ⟨recOutSt_of_mem_regs hR rfl rfl (fun r hr => hreg r (fun h => hd (h ▸ hr))),
        rfl, by simp only [execs_cons, execs_nil, exec, set_regs, Function.update_self], hreg⟩)
    le_rfl

/-- `ldScr s d` (`3` instrs) preserving `RecOutSt` and memory (`d ∉ recCoreRegs`, `d ≠ u5`). -/
theorem recLdScr_det (o s : Nat) (d : Fin numRegs) (hb : BlockAt p o (ldScr s d))
    (fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hs : s ≤ 15) (hd5 : d ≠ u5) (hd : d ∉ recCoreRegs) (hfh : Fits w (hp + 15)) :
    DetB (spec := spec) w M p o 3 (RecOutSt w fp hp m0 q0 isB xs) (execs (ldScr s d))
      (fun c c' => RecOutSt w fp hp m0 q0 isB xs c' ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs d = c.data.mem (hp + s) ∧
        ∀ i : Fin numRegs, i ≠ d → i ≠ u5 → c'.data.regs i = c.data.regs i) 3 :=
  (ldScr_det (spec := spec) (M := M) o s d hb hp hw hs hd5 hfh).mono'
    (fun _ hR => hR.1.2.2.1)
    (fun _ _ hR ⟨hq, hm, hdv, hreg⟩ =>
      ⟨recOutSt_of_mem_regs hR hq hm (fun r hr => hreg r (fun h => hd (h ▸ hr))
          (fun h => by subst h; simp +decide at hr)),
       hm, hdv, hreg⟩) le_rfl

/-- `ldScr s d ++ [.const r2 v]` (`4` instrs) preserving `RecOutSt` and memory. -/
theorem recLdScrConst_det (o s : Nat) (d r2 : Fin numRegs) (v : Nat)
    (hb : BlockAt p o (ldScr s d ++ [.const r2 v]))
    (fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hs : s ≤ 15) (hv : Fits w v) (hd5 : d ≠ u5) (hd : d ∉ recCoreRegs)
    (hr2 : r2 ∉ recCoreRegs) (hdr2 : d ≠ r2) (hfh : Fits w (hp + 15)) :
    DetB (spec := spec) w M p o 4 (RecOutSt w fp hp m0 q0 isB xs)
      (execs (ldScr s d ++ [.const r2 v]))
      (fun c c' => RecOutSt w fp hp m0 q0 isB xs c' ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs d = c.data.mem (hp + s) ∧ c'.data.regs r2 = v ∧
        ∀ i : Fin numRegs, i ≠ d → i ≠ r2 → i ≠ u5 → c'.data.regs i = c.data.regs i) 4 := by
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 3) hb (by simp)
  have h1 := recLdScr_det (spec := spec) (M := M) o s d hb1 fp hp m0 q0 isB xs hw hs hd5 hd hfh
  have h2 := recConst_det (spec := spec) (M := M) (o + 3) r2 v hb2 fp hp m0 q0 isB xs hv hr2
  refine (det_seq h1 h2 (fun _ _ _ h => h.1)).mono' (fun _ h => h) ?_ le_rfl
  · intro c _ _ ⟨⟨_, hm1, hd1, hreg1⟩, hR2, hm2, hr2v, hreg2⟩
    have hfun : execs [.const r2 v] (execs (ldScr s d) c) = execs (ldScr s d ++ [.const r2 v]) c := by
      simp [ldScr, execs_cons, execs_nil]
    rw [hfun] at hR2 hm2 hr2v hreg2
    exact ⟨hR2, hm2.trans hm1, (hreg2 d hdr2).trans hd1, hr2v,
      fun i hid hir2 hi5 => (hreg2 i hir2).trans (hreg1 i hid hi5)⟩

/-- `stScr s src` (`3` instrs) updating `mem[hp + s]` and preserving `RecOutSt`. -/
theorem recStScr_det (o s : Nat) (src : Fin numRegs) (hb : BlockAt p o (stScr s src))
    (fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hs1 : 1 ≤ s) (hs16 : s < 16) (hsrc5 : src ≠ u5) (hfh : Fits w (hp + 15)) :
    DetB (spec := spec) w M p o 3 (RecOutSt w fp hp m0 q0 isB xs) (execs (stScr s src))
      (fun c c' => RecOutSt w fp hp m0 q0 isB xs c' ∧
        c'.data.mem = Function.update c.data.mem (hp + s) (c.data.regs src) ∧
        ∀ i : Fin numRegs, i ≠ u5 → c'.data.regs i = c.data.regs i) 3 :=
  (stScr_det (spec := spec) (M := M) o s src hb hp hw (by omega) hsrc5 hfh).mono'
    (fun _ hR => hR.1.2.2.1)
    (fun _ _ hR ⟨hq, hm, hreg⟩ =>
      ⟨recOutSt_of_upd_scr hR hs1 hs16 hq hm
          (fun r hr => hreg r (fun h => by subst h; simp +decide at hr)),
       hm, hreg⟩) le_rfl

/-- `[.const d v] ++ stScr s d` (`4` instrs) storing constant `v` into `mem[hp + s]`. -/
theorem recConstStScr_det (o s : Nat) (d : Fin numRegs) (v : Nat)
    (hb : BlockAt p o ([.const d v] ++ stScr s d))
    (fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hs1 : 1 ≤ s) (hs16 : s < 16) (hv : Fits w v) (hd5 : d ≠ u5)
    (hd : d ∉ recCoreRegs) (hfh : Fits w (hp + 15)) :
    DetB (spec := spec) w M p o 4 (RecOutSt w fp hp m0 q0 isB xs)
      (execs ([.const d v] ++ stScr s d))
      (fun c c' => RecOutSt w fp hp m0 q0 isB xs c' ∧
        c'.data.mem = Function.update c.data.mem (hp + s) v ∧
        c'.data.regs d = v ∧
        ∀ i : Fin numRegs, i ≠ d → i ≠ u5 → c'.data.regs i = c.data.regs i) 4 := by
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 1) hb (by simp)
  have h1 := recConst_det (spec := spec) (M := M) o d v hb1 fp hp m0 q0 isB xs hv hd
  have h2 := recStScr_det (spec := spec) (M := M) (o + 1) s d hb2 fp hp m0 q0 isB xs hw hs1 hs16 hd5 hfh
  refine (det_seq h1 h2 (fun _ _ _ h => h.1)).mono' (fun _ h => h) ?_ le_rfl
  · intro c _ _ ⟨⟨_, hm1, hdv, hreg1⟩, hR2, hm2, hreg2⟩
    have hfun : execs (stScr s d) (execs [.const d v] c) = execs ([.const d v] ++ stScr s d) c := rfl
    rw [hfun] at hR2 hm2 hreg2
    exact ⟨hR2, by rw [hfun, hm2, hm1, hdv], (hreg2 d hd5).trans hdv,
      fun i hid hi5 => (hreg2 i hi5).trans (hreg1 i hid)⟩

/-- `ldScr 3 u1 ++ [.const u4 1, .bin .add u1 u1 u4] ++ stScr 3 u1 ++ [.const u4 lim]` (`9` instrs):
increments scratch slot 3 (`k ↦ k + 1`) and loads `u1 = k + 1`, `u4 = lim`. -/
theorem recIncScr3_det (o k lim : Nat)
    (hb : BlockAt p o (ldScr 3 u1 ++ [.const u4 1, .bin .add u1 u1 u4] ++ stScr 3 u1 ++ [.const u4 lim]))
    (fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hk : Fits w (k + 1)) (hlim : Fits w lim) (hfh : Fits w (hp + 15)) :
    DetB (spec := spec) w M p o 9
      (fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.mem (hp + 3) = k)
      (execs (ldScr 3 u1 ++ [.const u4 1, .bin .add u1 u1 u4] ++ stScr 3 u1 ++ [.const u4 lim]))
      (fun c c' => RecOutSt w fp hp m0 q0 isB xs c' ∧
        c'.data.mem = Function.update c.data.mem (hp + 3) (k + 1) ∧
        c'.data.regs u1 = k + 1 ∧ c'.data.regs u4 = lim ∧
        ∀ i : Fin numRegs, i ≠ u1 → i ≠ u4 → i ≠ u5 → c'.data.regs i = c.data.regs i) 9 := by
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hb).mono'
    (fun c ⟨hR, hs3⟩ => by
      det_simp [ldScr, stScr, hR.1.2.2.1, hs3]
      exact ⟨fits_64 hw (by decide), fits_mono hfh (by omega), fits_64 hw (by decide), hk,
        fits_64 hw (by decide), fits_mono hfh (by omega), hlim⟩)
    (fun c _ ⟨hR, hs3⟩ _ => by
      have hm : (execs (ldScr 3 u1 ++ [.const u4 1, .bin .add u1 u1 u4] ++ stScr 3 u1 ++ [.const u4 lim]) c).data.mem =
          Function.update c.data.mem (hp + 3) (k + 1) := by
        det_simp [ldScr, stScr, hR.1.2.2.1, hs3]
      have hreg : ∀ i : Fin numRegs, i ≠ u1 → i ≠ u4 → i ≠ u5 →
          (execs (ldScr 3 u1 ++ [.const u4 1, .bin .add u1 u1 u4] ++ stScr 3 u1 ++ [.const u4 lim]) c).data.regs i =
            c.data.regs i := fun i h1 h4 h5 => by
        simp only [ldScr, stScr, List.cons_append, List.nil_append, execs_cons, execs_nil, exec,
          set_regs, set_mem, Function.update_of_ne h1, Function.update_of_ne h4, Function.update_of_ne h5]
      exact ⟨recOutSt_of_upd_scr hR (by decide) (by decide) (execs_queries _ _) hm
          (fun r hr => hreg r (by intro h; subst h; simp +decide at hr)
            (by intro h; subst h; simp +decide at hr)
            (by intro h; subst h; simp +decide at hr)),
        hm, by det_simp [ldScr, stScr, hR.1.2.2.1, hs3], by det_simp [ldScr, stScr], hreg⟩) le_rfl

/-- `[.const u5 d, .bin .add xS xS u5]` (`2` instrs): advances `xS := S + d`. -/
theorem recAdvXS_det (o d S : Nat) (hb : BlockAt p o [.const u5 d, .bin .add xS xS u5])
    (fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hd : Fits w d) (hS : Fits w (S + d)) :
    DetB (spec := spec) w M p o 2
      (fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xS = S)
      (execs [.const u5 d, .bin .add xS xS u5])
      (fun c c' => RecOutSt w fp hp m0 q0 isB xs c' ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs xS = S + d ∧
        ∀ i : Fin numRegs, i ≠ xS → i ≠ u5 → c'.data.regs i = c.data.regs i) 2 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hb).mono'
    (fun _ ⟨_, hxS⟩ => by det_simp [hxS]; exact ⟨hd, hS⟩)
    (fun c _ ⟨hR, hxS⟩ _ =>
      ⟨recOutSt_regOnly hR (by rfl), rfl, by det_simp [hxS],
       fun i hiS hi5 => by
         simp only [execs_cons, execs_nil, exec, set_regs,
           Function.update_of_ne hiS, Function.update_of_ne hi5]⟩) le_rfl

/-- `iteCode` true-branch combinator taking `∃ g, DetB ...` directly with minimal boilerplate. -/
theorem recIteT {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o L ot lt tT tB : Nat}
    {Pre PreT Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (iteCode cnd e t o))
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hT : BlockAt p ot t → ∃ gT, DetB (spec := spec) w M p ot lt PreT gT (fun _ c' => Post c') tT)
    (hPT : ∀ c, c.pc = o → Pre c → PreT (goto c ot) := by intro _ _ h; exact h)
    (hot : o + e.length + 2 = ot := by simp; try omega)
    (hlt : t.length = lt := by simp; try omega)
    (hL : e.length + 2 + lt = L := by simp; try omega)
    (ht : tT + 2 ≤ tB := by omega) :
    ∃ g, DetB (spec := spec) w M p o L Pre g (fun _ c' => Post c') tB :=
  detMonoEx (iteTrue hb (hT (iteArms (o + 1) ot hb rfl hot).2) hc (by simpa [hot] using hPT) hot hlt (by rw [hlt]; exact hL))
    (fun _ h => h) (fun _ _ _ h => h) ht

/-- `iteCode` false-branch combinator taking `∃ g, DetB ...` directly with minimal boilerplate. -/
theorem recIteF {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o L le tE tB : Nat}
    {Pre PreE Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (iteCode cnd e t o))
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hE : BlockAt p (o + 1) e → ∃ gE, DetB (spec := spec) w M p (o + 1) le PreE gE (fun _ c' => Post c') tE)
    (hPE : ∀ c, c.pc = o → Pre c → PreE (goto c (o + 1)) := by intro _ _ h; exact h)
    (hPost : ∀ c pc', Post c → Post (goto c pc') := by intro _ _ h; exact h)
    (hle : e.length = le := by simp; try omega)
    (hL : le + 2 + t.length = L := by simp; try omega)
    (ht : tE + 2 ≤ tB := by omega) :
    ∃ g, DetB (spec := spec) w M p o L Pre g (fun _ c' => Post c') tB :=
  detMonoEx (iteFalse hb hPost (hE (iteArms (o + 1) (o + e.length + 2) hb rfl rfl).1) hc hPE rfl hle (by rw [hle]; exact hL))
    (fun _ h => h) (fun _ _ _ h => h) ht

/-- Combined `ldScr s d ++ [.const u4 v] ++ iteCode (.eq d u4) e t (o + 4)` (true branch, `val = v`).
Eliminates `blockAt_split`, `ite_arms`, `ldScr ++ const` straight-line proof, and `ite_true_det'` in one call! -/
theorem recScrIteT {o s v L ot lt tT tB : Nat} {d : Fin numRegs}
    {e t : List (RAMInstr numRegs)} {fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {isB : Bool}
    {xs : List (BitVec 8)} {Pre Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o ((ldScr s d ++ [.const u4 v]) ++ iteCode (.eq d u4) e t (o + 4)))
    (hw : 64 ≤ w) (hs : s ≤ 15) (hv : Fits w v) (hd5 : d ≠ u5) (hd4 : d ≠ u4)
    (hd : d ∉ recCoreRegs) (hfh : Fits w (hp + 15))
    (hPreR : ∀ c, Pre c → RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.mem (hp + s) = v)
    (hPreKeep : ∀ c c', Pre c → RecOutSt w fp hp m0 q0 isB xs c' → c'.data.mem = c.data.mem →
      (∀ i : Fin numRegs, i ≠ d → i ≠ u4 → i ≠ u5 → c'.data.regs i = c.data.regs i) → Pre c')
    (hT : BlockAt p ot t → ∃ gT, DetB (spec := spec) w M p ot lt Pre gT (fun _ c' => Post c') tT)
    (hPreGoto : ∀ c pc', Pre c → Pre (goto c pc') := by intro _ _ h; exact h)
    (hot : o + 4 + e.length + 2 = ot := by simp; try omega)
    (hlt : t.length = lt := by simp; try omega)
    (hL : 4 + (e.length + 2 + lt) = L := by simp; try omega)
    (ht : 4 + (tT + 2) ≤ tB := by omega) :
    ∃ g, DetB (spec := spec) w M p o L Pre g (fun _ c' => Post c') tB := by
  obtain ⟨hbLd, hbI⟩ := blkSplit (oB := o + 4) hb (by simp)
  have hLd : ∃ g, DetB (spec := spec) w M p o 4 Pre g
      (fun _ c1 => Pre c1 ∧ c1.data.regs d = v ∧ c1.data.regs u4 = v) 4 :=
    detLiftEx (recLdScrConst_det o s d u4 v hbLd fp hp m0 q0 isB xs hw hs hv hd5 hd (by decide) hd4 hfh)
      (fun _ h => (hPreR _ h).1)
      (fun c _ hP ⟨hR', hm', hd', hu4', hreg⟩ =>
        ⟨hPreKeep c _ hP hR' hm' hreg, hd'.trans (hPreR c hP).2, hu4'⟩)
  have hI : ∃ g, DetB (spec := spec) w M p (o + 4) (e.length + 2 + lt)
      (fun c1 => Pre c1 ∧ c1.data.regs d = v ∧ c1.data.regs u4 = v) g (fun _ c' => Post c') (tT + 2) :=
    recIteT hbI (fun _ _ ⟨_, hd', hu4'⟩ => by simp [condHolds, hd', hu4']) hT
      (fun c _ ⟨hP, _, _⟩ => hPreGoto c ot hP) hot hlt rfl le_rfl
  exact detSeqEx hLd hI rfl hL ht

/-- Combined `ldScr s d ++ [.const u4 v] ++ iteCode (.eq d u4) e t (o + 4)` (false branch, `val ≠ v`). -/
theorem recScrIteF {o s v val L le tE tB : Nat} {d : Fin numRegs}
    {e t : List (RAMInstr numRegs)} {fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {isB : Bool}
    {xs : List (BitVec 8)} {Pre Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o ((ldScr s d ++ [.const u4 v]) ++ iteCode (.eq d u4) e t (o + 4)))
    (hw : 64 ≤ w) (hs : s ≤ 15) (hv : Fits w v) (hd5 : d ≠ u5) (hd4 : d ≠ u4)
    (hd : d ∉ recCoreRegs) (hfh : Fits w (hp + 15)) (hne : val ≠ v)
    (hPreR : ∀ c, Pre c → RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.mem (hp + s) = val)
    (hPreKeep : ∀ c c', Pre c → RecOutSt w fp hp m0 q0 isB xs c' → c'.data.mem = c.data.mem →
      (∀ i : Fin numRegs, i ≠ d → i ≠ u4 → i ≠ u5 → c'.data.regs i = c.data.regs i) → Pre c')
    (hE : BlockAt p (o + 5) e → ∃ gE, DetB (spec := spec) w M p (o + 5) le Pre gE (fun _ c' => Post c') tE)
    (hPreGoto : ∀ c pc', Pre c → Pre (goto c pc') := by intro _ _ h; exact h)
    (hPostGoto : ∀ c pc', Post c → Post (goto c pc') := by intro _ _ h; exact h)
    (hle : e.length = le := by simp; try omega)
    (hL : 4 + (le + 2 + t.length) = L := by simp; try omega)
    (ht : 4 + (tE + 2) ≤ tB := by omega) :
    ∃ g, DetB (spec := spec) w M p o L Pre g (fun _ c' => Post c') tB := by
  obtain ⟨hbLd, hbI⟩ := blkSplit (oB := o + 4) hb (by simp)
  have hLd : ∃ g, DetB (spec := spec) w M p o 4 Pre g
      (fun _ c1 => Pre c1 ∧ c1.data.regs d = val ∧ c1.data.regs u4 = v) 4 :=
    detLiftEx (recLdScrConst_det o s d u4 v hbLd fp hp m0 q0 isB xs hw hs hv hd5 hd (by decide) hd4 hfh)
      (fun _ h => (hPreR _ h).1)
      (fun c _ hP ⟨hR', hm', hd', hu4', hreg⟩ =>
        ⟨hPreKeep c _ hP hR' hm' hreg, hd'.trans (hPreR c hP).2, hu4'⟩)
  have hI : ∃ g, DetB (spec := spec) w M p (o + 4) (le + 2 + t.length)
      (fun c1 => Pre c1 ∧ c1.data.regs d = val ∧ c1.data.regs u4 = v) g (fun _ c' => Post c') (tE + 2) :=
    recIteF hbI (fun _ _ ⟨_, hd', hu4'⟩ => by simp [condHolds, hd', hu4', hne]) hE
      (fun c _ ⟨hP, _, _⟩ => hPreGoto c (o + 5) hP) hPostGoto hle rfl le_rfl
  exact detSeqEx hLd hI rfl hL ht

end Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesRecOut
