/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.Scalar  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.RamLib.Control  -- proof-setup: allow-public-import

/-! # DSL → word-RAM compiler: branching and binding templates (`ite`, `letE`, `caseOpt`, `caseSum`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.Branch

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMCond RAMBinOp RAMData Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr)
open RamLib.Run (obind obind_pure_some)
open RamLib.Spec (BlockSpec BlockAt)
open RamLib.Instr (goto condHolds)
open RamLib.Control (ite_spec)
open Interface (numRegs regHp regFp Slots Repr FrameDiscipline exprFitsW ValFitsW EnvFitsW FrameRepr)
open Spec (FramePre ExprOK)
open Prims (exec execs SafeAll Safe safeAll_append loadSlot constR loadSlot_safe constR_safe execs_queries loadOff storeSlot Repr_update)
open Compose (Mid FramePre.mono_head ExprOK.mono_time pre_of_mid seq_det straight_det disc_repr FinPost FinPost.mid)
open Templates.Common (OptTB ITchB IsTchB execs_optTB ExprOKB cPre)
open Templates.Scalar (r2 r3 r4 pre_fits fits_one copyFin copyFin_spec copyFin_length)
open Fits (exprFitsW_val)
open OracleComp OracleSpec

local notation "Cfg" => RAMCfg numRegs
local notation "Prog" => RAMProgram numRegs
local notation "Instr" => RAMInstr numRegs
local macro "Enc" s:term:max : term => `((b : ($s : Sig).Base) → ($s : Sig).den b → List Bool)
local macro "AllSpec" s:ident "," body:term : term =>
  `(∀ {ι : Type} {$s : OracleSpec ι} [BitCodec ($s).Domain] [BitCodec (Σ q : ($s).Domain, ($s).Range q)], $body)
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "rg" c:term:max r:term:max : term => `(($c).data.regs $r)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

local macro "br_ev" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
    r2, r3, r4, regFp, regHp, loadSlot, loadOff, storeSlot, constR, $ls,*])
local macro "br_tch" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp [IsTchB, ITchB, exec, RAMData.set, Function.update, RAMBinOp.eval,
      r2, r3, r4, regFp, regHp, loadSlot, loadOff, storeSlot, constR, $ls,*]
    try repeat' apply And.intro
    all_goals first | exact trivial | omega))

variable {S : Sig}

theorem framePre_congr {w : Nat} {enc : Enc S} {Γ : List (Ty S)} {ρ : Env Γ} {offs : Slots}
    {hb dst room head : Nat} {c c' : Cfg} (hfp : rfp c' = rfp c) (hhp : rhp c' = rhp c)
    (hm : mm c' = mm c) (h : FramePre w enc ρ offs hb dst room head c) :
    FramePre w enc ρ offs hb dst room head c' := by
  simp only [FramePre] at h ⊢; rw [hfp, hhp, hm]; exact h

theorem mid_congr {dst room s : Nat} {c₀ c c' : Cfg} (h : Mid dst room s c₀ c)
    (hfp : rfp c' = rfp c) (hhp : rhp c' = rhp c) (hm : mm c' = mm c) : Mid dst room s c₀ c' :=
  ⟨hfp.trans h.1, by rw [hhp]; exact h.2.1, by rw [hhp]; exact h.2.2.1,
    fun a ha hw => by rw [hm]; exact h.2.2.2 a ha hw⟩

theorem det_ite {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : Prog}
    {o le lt tT tE : Nat} (cnd : RAMCond numRegs) {Pre PreT PreE : Cfg → Prop}
    {PT PE : Cfg → Cfg → Prop} {gT gE : Cfg → Cfg}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hT : BlockSpec (spec := spec) w M p (o + le + 2) lt PreT
      (fun c c' => c' = gT c ∧ PT c c') tT (fun c => pure (some (gT c))))
    (hE : BlockSpec (spec := spec) w M p (o + 1) le PreE
      (fun c c' => c' = gE c ∧ PE c c') tE (fun c => pure (some (gE c))))
    (hPT : ∀ c, Pre c → condHolds c cnd = true → PreT (goto c (o + le + 2)))
    (hPE : ∀ c, Pre c → condHolds c cnd = false → PreE (goto c (o + 1))) :
    BlockSpec (spec := spec) w M p o (le + 2 + lt) Pre
      (fun c c' => c' = (if condHolds c cnd = true then gT (goto c (o + le + 2))
          else goto (gE (goto c (o + 1))) (o + (le + 2 + lt))) ∧
        (if condHolds c cnd = true then PT (goto c (o + le + 2)) (gT (goto c (o + le + 2)))
          else PE (goto c (o + 1)) (gE (goto c (o + 1)))))
      (1 + max tT (tE + 1))
      (fun c => pure (some (if condHolds c cnd = true then gT (goto c (o + le + 2))
        else goto (gE (goto c (o + 1))) (o + (le + 2 + lt))))) := by
  refine ((ite_spec cnd hbr hj hT hE (fun c _ hc h => hPT c hc h) (fun c _ hc h => hPE c hc h)).congr_f
    fun c _ => by by_cases h : condHolds c cnd = true <;> simp [h, obind_pure_some]).mono (fun _ h => h) ?_ le_rfl
  rintro c _ _ ⟨hpc, hP⟩; refine ⟨hpc, ?_⟩
  by_cases h : condHolds c cnd = true
  · simp only [h, ↓reduceIte] at hP ⊢; obtain ⟨rfl, hq⟩ := hP; exact ⟨rfl, hq⟩
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hP ⊢; obtain ⟨_, ⟨rfl, hq⟩, rfl⟩ := hP; exact ⟨rfl, hq⟩

@[expose] def iteHead (dst : Nat) : List Instr := loadSlot r2 r4 (dst + 1) ++ constR r3 0
@[simp] theorem iteHead_length (dst : Nat) : (iteHead dst).length = 4 := rfl
theorem iteHead_safe {w : Nat} (dst : Nat) (c : Cfg) (hk : Fits w (dst + 1))
    (ha : Fits w (rfp c + (dst + 1))) (h0 : Fits w 0) : SafeAll w (iteHead dst) c :=
  (safeAll_append _ _ _ _).2 ⟨loadSlot_safe w c r2 r4 (dst + 1) hk ha (by decide), constR_safe w _ r3 0 h0⟩
theorem iteHead_facts (dst : Nat) (c : Cfg) :
    mm (execs (iteHead dst) c) = mm c ∧ rfp (execs (iteHead dst) c) = rfp c ∧ rhp (execs (iteHead dst) c) = rhp c ∧
    rg (execs (iteHead dst) c) r2 = mm c (rfp c + (dst + 1)) ∧ rg (execs (iteHead dst) c) r3 = 0 := by br_ev [iteHead]

@[expose] def sumHead (dst : Nat) : List Instr := loadSlot r2 r4 (dst + 1) ++ loadOff r2 r2 r4 0 ++ constR r3 0
@[simp] theorem sumHead_length (dst : Nat) : (sumHead dst).length = 7 := rfl
theorem sumHead_facts (dst : Nat) (c : Cfg) :
    mm (execs (sumHead dst) c) = mm c ∧ rfp (execs (sumHead dst) c) = rfp c ∧ rhp (execs (sumHead dst) c) = rhp c ∧
    rg (execs (sumHead dst) c) r2 = mm c (mm c (rfp c + (dst + 1))) ∧ rg (execs (sumHead dst) c) r3 = 0 := by br_ev [sumHead]
theorem sumHead_safe {w : Nat} (dst : Nat) (c : Cfg) (hk : Fits w (dst + 1))
    (ha : Fits w (rfp c + (dst + 1))) (h0 : Fits w 0) (hx : Fits w (mm c (rfp c + (dst + 1)))) :
    SafeAll w (sumHead dst) c := by simp only [regFp] at ha hx; br_ev [sumHead, hk, ha, h0, hx]

@[expose] def payloadCopy (dst i k : Nat) : List Instr :=
  loadSlot r2 r4 (dst + 1) ++ loadOff r2 r2 r4 i ++ storeSlot r2 r4 (dst + k)
@[simp] theorem payloadCopy_length (dst i k : Nat) : (payloadCopy dst i k).length = 9 := rfl

private theorem iteHead_isTchB {B : Nat} (dst : Nat) {c : Cfg} (hd1 : rfp c + (dst + 1) < B) :
    IsTchB B (iteHead dst) c := by simp only [regFp] at hd1; br_tch [iteHead]
private theorem sumHead_isTchB {B : Nat} (dst : Nat) {c : Cfg} (hd1 : rfp c + (dst + 1) < B)
    (hx : mm c (rfp c + (dst + 1)) < B) : IsTchB B (sumHead dst) c := by simp only [regFp] at hd1 hx; br_tch [sumHead]
private theorem payloadCopy_isTchB {B : Nat} (dst i k : Nat) {c : Cfg} (hd1 : rfp c + (dst + 1) < B)
    (hdk : rfp c + (dst + k) < B) (hxi : mm c (rfp c + (dst + 1)) + i < B) :
    IsTchB B (payloadCopy dst i k) c := by simp only [regFp] at hd1 hdk hxi; br_tch [payloadCopy]
private theorem copyFin_isTchB {B : Nat} (k dst : Nat) {c : Cfg} (hk : rfp c + k < B) (hd : rfp c + dst < B) :
    IsTchB B (copyFin k dst) c := by simp only [regFp] at hk hd; br_tch [copyFin]

section Templates

variable {O : Ops S} {w : Nat} {M : RAMMacros} {enc : Enc S} {p : Prog} {Γ : List (Ty S)}

local notation "FP" => FramePre w enc
local notation "RP" => Interface.Repr w enc
local notation "FD" => FrameDiscipline w enc
local notation "eFW" => exprFitsW w enc
local notation "EO" => ExprOK w M enc p
local notation "BA" => BlockAt p
local macro:max "EB" tr:term:max : term => `(ExprOKB $tr w M enc p)
local macro "BrLt" a:term:max b:term:max : term => `(p[$a]? = some (.branch (.lt r3 r2) $b))
local macro "Jmp" a:term:max b:term:max : term => `(p[$a]? = some (.jump $b))
local macro "SR" hb:term:max c:term:max t:term:max v:term:max k:term:max : term =>
  `(RP $hb (rhp $c) (mm $c) $t $v (mm $c (rfp $c + $k)))

private abbrev HeadF (head : List Instr) (dec : (Nat → Nat) → Nat → Nat) : Prop :=
  ∀ c : Cfg, mm (execs head c) = mm c ∧ rfp (execs head c) = rfp c ∧ rhp (execs head c) = rhp c ∧
    rg (execs head c) r2 = dec (mm c) (rfp c) ∧ rg (execs head c) r3 = 0

private abbrev ArmBS (tr : Bool) {ts t : Ty S} (o len : Nat) (x : Expr O Γ t) (e : Expr O Γ ts)
    (dec : (Nat → Nat) → Nat → Nat) (offs : Slots) (dst room : Nat) (tArm : Env Γ → Nat) (cond : Cfg → Prop) : Prop :=
  ∀ ρ hb, AllSpec spec, ∃ g : Cfg → Cfg, BlockSpec (spec := spec) w M p o len
    (fun c => FP ρ offs hb dst room (tArm ρ) c ∧ eFW x ρ ∧ SR hb c ts (e.eval ρ) (dst + 1) ∧
      rg c r2 = dec (mm c) (rfp c) ∧ cond c)
    (fun c c' => c' = g c ∧ c'.queries = c.queries ∧ Mid dst room (tArm ρ) c c' ∧
      RP hb (rhp c') (mm c') t (x.eval ρ) (mm c' (rfp c + dst)) ∧ OptTB tr (rhp c + tArm ρ) c c')
    (tArm ρ) (fun c => pure (some (g c)))

theorem fits_ite {t : Ty S} {x : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ} (h : eFW (Expr.ite x a b) ρ) :
    eFW x ρ ∧ (if x.eval ρ then eFW a ρ else eFW b ρ) := h

theorem vacuous {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {o len t : Nat} {Pre : Cfg → Prop}
    {Post : Cfg → Cfg → Prop} {f : Cfg → OracleComp (unifSpec + spec) (Option Cfg)}
    (h : ∀ c, ¬ Pre c) : BlockSpec (spec := spec) w M p o len Pre Post t f :=
  ⟨fun c hc => absurd hc.2 (h c), fun c hc => absurd hc.2 (h c)⟩

private theorem caseGenB {tr : Bool} {ts t : Ty S} {x : Expr O Γ t} {e : Expr O Γ ts}
    {head : List Instr} {dec : (Nat → Nat) → Nat → Nat} {offs : Slots} {dst room o ls hl le lt : Nat}
    {tS tArm : Env Γ → Nat} (hroom : 2 ≤ room) (hfits : ∀ ρ, eFW x ρ → eFW e ρ)
    (hS : EB tr o ls e offs (dst + 1) (room - 1) tS) (hhead : BA (o + ls) head) (hhl : head.length = hl)
    (hHF : HeadF head dec)
    (hsafe : ∀ ρ hb c, FP ρ offs hb dst room hl c → SR hb c ts (e.eval ρ) (dst + 1) → SafeAll w head c)
    (htchH : tr = true → ∀ ρ hb c, FP ρ offs hb dst room hl c → SR hb c ts (e.eval ρ) (dst + 1) →
      IsTchB (rhp c + hl) head c)
    (hbr : BrLt (o + (ls + hl)) (o + (ls + hl) + le + 2))
    (hE : ArmBS (w := w) (M := M) (enc := enc) (p := p) tr (o + (ls + hl) + 1) le x e dec offs dst room tArm
      (fun c => rg c r2 = 0))
    (hj : Jmp (o + (ls + hl) + 1 + le) (o + (ls + hl) + (le + 2 + lt)))
    (hT : ArmBS (w := w) (M := M) (enc := enc) (p := p) tr (o + (ls + hl) + le + 2) lt x e dec offs dst room tArm
      (fun c => 0 < rg c r2)) :
    EB tr o (ls + hl + (le + 2 + lt)) x offs dst room (fun ρ => tS ρ + (hl + (tArm ρ + 2))) := fun ρ hb _ spec _ _ => by
  obtain ⟨gS, hS⟩ := hS ρ hb (spec := spec)
  obtain ⟨gE, hE⟩ := hE ρ hb (spec := spec)
  obtain ⟨gT, hT⟩ := hT ρ hb (spec := spec)
  let Ttot := tS ρ + (hl + (tArm ρ + 2))
  have hS' := hS.mono (Pre' := fun c => c.pc = o ∧ FP ρ offs hb dst room Ttot c ∧ eFW x ρ)
    (fun c h => ⟨h.1, cPre h.2.1 (Mid.refl dst room c) (by omega) (by omega), hfits ρ h.2.2⟩) (fun _ _ _ h => h) le_rfl
  have keyS : ∀ c, FP ρ offs hb dst room Ttot c → FD ts hb (dst + 1) (room - 1) (tS ρ) c (e.eval ρ) (gS c) →
      Mid dst room (tS ρ) c (gS c) ∧ FP ρ offs hb dst room (hl + (tArm ρ + 2)) (gS c) ∧
        SR hb (gS c) ts (e.eval ρ) (dst + 1) := fun c hP hd =>
    let hm := (Mid.ofDisc hd).widen (dst := dst) (room := room) (by omega) (by omega)
    ⟨hm, cPre hP hm (j := 0) (Nat.zero_le _) le_rfl, disc_repr hd⟩
  have hH := straight_det (spec := spec) (w := w) (M := M) head hhead; rw [hhl] at hH
  have hSH := seq_det hS' hH fun c _ hP hq =>
    let ⟨_, k2, k3⟩ := keyS c hP.1 hq.2.1; hsafe ρ hb _ (FramePre.mono_head k2 (by omega)) k3
  have hBr := det_ite (spec := spec) (w := w) (M := M) (p := p) (o := o + (ls + hl)) (.lt r3 r2)
    (Pre := fun c => FP ρ offs hb dst room (tArm ρ + 2) c ∧ eFW x ρ ∧
      SR hb c ts (e.eval ρ) (dst + 1) ∧ rg c r3 = 0 ∧ rg c r2 = dec (mm c) (rfp c)) hbr hj hT hE
    (fun _ ⟨hF, hfit, hr, h3c, h2c⟩ hc => ⟨FramePre.mono_head hF (by omega), hfit, hr, h2c, by simpa [condHolds, h3c] using hc⟩)
    (fun _ ⟨hF, hfit, hr, h3c, h2c⟩ hc =>
      ⟨FramePre.mono_head hF (by omega), hfit, hr, h2c, Nat.eq_zero_of_not_pos (by simpa [condHolds, h3c] using hc)⟩)
  have hAll := seq_det hSH hBr fun c _ hP ⟨⟨_, hd, _⟩, _⟩ => by
    obtain ⟨_, k2, k3⟩ := keyS c hP.1 hd; obtain ⟨hm, hf, hh, h2, h3⟩ := hHF (gS c)
    exact ⟨FramePre.mono_head (framePre_congr hf hh hm k2) (by omega), hP.2, by rw [hh, hm, hf]; exact k3, h3, by rw [h2, hm, hf]⟩
  refine ⟨_, hAll.mono (fun _ h => h) ?_ (by beta_reduce; omega)⟩
  rintro c _ ⟨-, hP, -⟩ ⟨hpc, rfl, ⟨⟨hqS, hdS, hTS⟩, -⟩, hBrP⟩
  obtain ⟨k1, k2, k3⟩ := keyS c hP hdS; obtain ⟨hm, hf, hh, _, _⟩ := hHF (gS c); have hm2 := mid_congr k1 hf hh hm
  have hTB0 : OptTB tr (rhp c + Ttot) c (execs head (gS c)) :=
    (hTS.mono (by omega)).trans ((execs_optTB (fun ht => htchH ht ρ hb (gS c) (FramePre.mono_head k2 (by omega)) k3)).mono
      (by have := k1.2.2.1; omega))
  have hhpH : rhp (execs head (gS c)) + tArm ρ ≤ rhp c + Ttot := by rw [hh]; have := k1.2.2.1; omega
  by_cases hcond : condHolds (execs head (gS c)) (.lt r3 r2) = true <;>
    (simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hBrP hpc ⊢; obtain ⟨hq, hm', hr, hTA⟩ := hBrP
     exact ⟨hpc, trivial, hq.trans ((execs_queries _ _).trans hqS),
       (hm2.trans hm').discipline (by omega) (by rw [← hm2.1]; exact hr), hTB0.trans (hTA.mono (by dsimp only [goto]; exact hhpH))⟩)

local macro "CaseArm" o:term:max l:term:max x:term:max ts:term:max e:term:max dec:term:max
    offs:term:max dst:term:max room:term:max tArm:term:max cond:term:max : term =>
  `(∀ ρ hb, AllSpec spec, ∃ g : Cfg → Cfg, BlockSpec (spec := spec) w M p $o $l
      (fun c => FP ρ $offs hb $dst $room ($tArm ρ) c ∧ eFW $x ρ ∧ SR hb c $ts (($e).eval ρ) ($dst + 1) ∧
        rg c r2 = $dec (mm c) (rfp c) ∧ $cond c)
      (fun c c' => c' = g c ∧ c'.queries = c.queries ∧ Mid $dst $room ($tArm ρ) c c' ∧
        RP hb (rhp c') (mm c') _ (($x).eval ρ) (mm c' (rfp c + $dst))) ($tArm ρ) (fun c => pure (some (g c))))

theorem caseGen {ts t : Ty S} (x : Expr O Γ t) (e : Expr O Γ ts) (head : List Instr)
    (dec : (Nat → Nat) → Nat → Nat) offs dst room o ls hl le lt tS (tArm : Env Γ → Nat)
    (hroom : 2 ≤ room) (hfits : ∀ ρ, eFW x ρ → eFW e ρ) (hS : EO o ls e offs (dst + 1) (room - 1) tS)
    (hhead : BA (o + ls) head) (hhl : head.length = hl)
    (hmem : ∀ c : Cfg, mm (execs head c) = mm c) (hfp : ∀ c : Cfg, rfp (execs head c) = rfp c)
    (hhp : ∀ c : Cfg, rhp (execs head c) = rhp c) (h3 : ∀ c : Cfg, rg (execs head c) r3 = 0)
    (h2 : ∀ c : Cfg, rg (execs head c) r2 = dec (mm c) (rfp c))
    (hsafe : ∀ ρ hb c, FP ρ offs hb dst room hl c → SR hb c ts (e.eval ρ) (dst + 1) → SafeAll w head c)
    (hbr : BrLt (o + (ls + hl)) (o + (ls + hl) + le + 2))
    (hE : CaseArm (o + (ls + hl) + 1) le x ts e dec offs dst room tArm (fun c => rg c r2 = 0))
    (hj : Jmp (o + (ls + hl) + 1 + le) (o + (ls + hl) + (le + 2 + lt)))
    (hT : CaseArm (o + (ls + hl) + le + 2) lt x ts e dec offs dst room tArm (fun c => 0 < rg c r2)) :
    EO o (ls + hl + (le + 2 + lt)) x offs dst room (fun ρ => tS ρ + (hl + (tArm ρ + 2))) :=
  (caseGenB (tr := false) hroom hfits (.ofOK hS) hhead hhl (fun c => ⟨hmem c, hfp c, hhp c, h2 c, h3 c⟩)
    hsafe (fun h => nomatch h) hbr
    (fun ρ hb => let ⟨g, hg⟩ := hE ρ hb; ⟨g, hg.mono (fun _ h => h) (fun _ _ _ ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e, trivial⟩) le_rfl⟩) hj
    (fun ρ hb => let ⟨g, hg⟩ := hT ρ hb; ⟨g, hg.mono (fun _ h => h) (fun _ _ _ ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e, trivial⟩) le_rfl⟩)).toOK

private theorem arm_of_okB {tr : Bool} {t : Ty S} {o len dst room T : Nat} {e x : Expr O Γ t}
    {offs : Slots} {time : Env Γ → Nat} {ρ : Env Γ} {hb : Nat} {Q : Cfg → Prop}
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (h : EB tr o len e offs dst room time) (hle : time ρ ≤ T) (hf : eFW x ρ → eFW e ρ) (hev : x.eval ρ = e.eval ρ) :
    ∃ g : Cfg → Cfg, BlockSpec (spec := spec) w M p o len (fun c => FP ρ offs hb dst room T c ∧ eFW x ρ ∧ Q c)
      (fun c c' => c' = g c ∧ c'.queries = c.queries ∧ Mid dst room T c c' ∧
        RP hb (rhp c') (mm c') t (x.eval ρ) (mm c' (rfp c + dst)) ∧ OptTB tr (rhp c + T) c c') T (fun c => pure (some (g c))) :=
  let ⟨g, hg⟩ := h ρ hb (spec := spec)
  ⟨g, hg.mono (fun _ ⟨hpc, hF, hfit, _⟩ => ⟨hpc, FramePre.mono_head hF hle, hf hfit⟩)
    (fun _ _ _ ⟨hpc, h1, h2, hd, hT⟩ => ⟨hpc, h1, h2, (Mid.ofDisc hd).mono hle, hev ▸ hd.2.2.2.1, hT.mono (by omega)⟩) hle⟩

private theorem iteHead_caseGenB {tr : Bool} {ts t : Ty S} {x : Expr O Γ t} {e : Expr O Γ ts}
    {offs : Slots} {dst room o ls le lt : Nat} {tS tArm : Env Γ → Nat}
    (hroom : 2 ≤ room) (hfits : ∀ ρ, eFW x ρ → eFW e ρ) (hS : EB tr o ls e offs (dst + 1) (room - 1) tS)
    (hhead : BA (o + ls) (iteHead dst)) (hbr : BrLt (o + (ls + 4)) (o + (ls + 4) + le + 2))
    (hj : Jmp (o + (ls + 4) + 1 + le) (o + (ls + 4) + (le + 2 + lt)))
    (hE : ArmBS (w := w) (M := M) (enc := enc) (p := p) tr (o + (ls + 4) + 1) le x e
      (fun m fp => m (fp + (dst + 1))) offs dst room tArm (fun c => rg c r2 = 0))
    (hT : ArmBS (w := w) (M := M) (enc := enc) (p := p) tr (o + (ls + 4) + le + 2) lt x e
      (fun m fp => m (fp + (dst + 1))) offs dst room tArm (fun c => 0 < rg c r2)) :
    EB tr o (ls + 4 + (le + 2 + lt)) x offs dst room (fun ρ => tS ρ + (4 + (tArm ρ + 2))) :=
  caseGenB (dec := fun m fp => m (fp + (dst + 1))) hroom hfits hS hhead rfl (iteHead_facts dst)
    (fun _ _ _ hF _ => iteHead_safe dst _ ((pre_fits hF).1 1 (by omega)).1 ((pre_fits hF).1 1 (by omega)).2
      (by have := fits_one hF; unfold Fits at *; omega))
    (fun _ _ _ _ hF _ => iteHead_isTchB dst (by have := hF.2.2.2.1; have := hF.2.2.2.2.1; omega)) hbr hE hj hT

local macro "IteT" F:term:max x:term:max a:term:max b:term:max offs:term:max dst:term:max room:term:max
    o:term:max lc:term:max la:term:max lb:term:max tC:term:max tA:term:max tB:term:max : term =>
  `(2 ≤ $room → $F $o $lc $x $offs ($dst + 1) ($room - 1) $tC → BA ($o + $lc) (iteHead $dst) →
    BrLt ($o + ($lc + 4)) ($o + ($lc + 4) + $lb + 2) → $F ($o + ($lc + 4) + 1) $lb $b $offs $dst $room $tB →
    Jmp ($o + ($lc + 4) + 1 + $lb) ($o + ($lc + 4) + ($lb + 2 + $la)) →
    $F ($o + ($lc + 4) + $lb + 2) $la $a $offs $dst $room $tA →
    $F $o ($lc + 4 + ($lb + 2 + $la)) (Expr.ite $x $a $b) $offs $dst $room (fun ρ => $tC ρ + max ($tA ρ) ($tB ρ) + 6))

local macro "vac_arm" hr:ident body:tactic : term =>
  `(⟨id, vacuous fun _ ⟨_, _, $hr, h2, h0⟩ => by dsimp only at h2 h0; $body⟩)

theorem ExprOKB_ite {tr : Bool} {t : Ty S} {x : Expr O Γ .bool} {a b : Expr O Γ t}
    {offs : Slots} {dst room o lc la lb : Nat} {tC tA tB : Env Γ → Nat} :
    IteT (EB tr) x a b offs dst room o lc la lb tC tA tB := fun hroom hC hhead hbr hB hj hA => by
  refine ExprOKB.mono_time (iteHead_caseGenB (tArm := fun ρ => max (tA ρ) (tB ρ)) hroom (fun _ h => (fits_ite h).1) hC hhead hbr hj ?_ ?_) (fun _ => by omega)
  · intro ρ hb _ spec _ _; cases hv : x.eval ρ
    · exact arm_of_okB hB (le_max_right _ _) (fun h => by simpa [hv] using (fits_ite h).2) (by simp [Expr.eval, hv])
    · exact vac_arm hr (simp [Interface.Repr] at hr; omega)
  · intro ρ hb _ spec _ _; cases hv : x.eval ρ
    · exact vac_arm hr (simp [Interface.Repr] at hr; omega)
    · exact arm_of_okB hA (le_max_left _ _) (fun h => by simpa [hv] using (fits_ite h).2) (by simp [Expr.eval, hv])

theorem ExprOK_ite {t : Ty S} (x : Expr O Γ .bool) (a b : Expr O Γ t) offs dst room o lc la lb tC tA tB :
    IteT EO x a b offs dst room o lc la lb tC tA tB :=
  fun hroom hC hhead hbr hB hj hA => (ExprOKB_ite (tr := false) hroom (.ofOK hC) hhead hbr (.ofOK hB) hj (.ofOK hA)).toOK

private theorem win_bindB {tr : Bool} {t u : Ty S} {ρ : Env Γ} {v : t.denote} {e : Expr O (t :: Γ) u}
    {offs : Slots} {dst room k o lp le sP tP : Nat} {tB : Env (t :: Γ) → Nat} {hb : Nat} {X : Cfg → Prop} {gP : Cfg → Cfg}
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (hk : 1 ≤ k) (hroom : k + 2 ≤ room)
    (hP : BlockSpec (spec := spec) w M p o lp (fun c => FP ρ offs hb dst room (sP + tB (.cons v ρ) + 6) c ∧ X c)
      (fun c c' => c' = gP c ∧ (c'.queries = c.queries ∧ Mid dst room sP c c' ∧
        SR hb c' t v (dst + k) ∧ OptTB tr (rhp c + (sP + tB (.cons v ρ) + 6)) c c'))
      tP (fun c => pure (some (gP c))))
    (hv : ∀ c, X c → EnvFitsW w enc ρ → ValFitsW w enc t v) (hX : ∀ c, X c → eFW e (.cons v ρ))
    (hB : EB tr (o + lp) le e ((dst + k) :: offs) (dst + k + 1) (room - (k + 1)) tB)
    (hfin : BA (o + lp + le) (copyFin (dst + k + 1) dst)) :
    ∃ g : Cfg → Cfg, BlockSpec (spec := spec) w M p o (lp + le + 6)
      (fun c => FP ρ offs hb dst room (sP + tB (.cons v ρ) + 6) c ∧ X c)
      (fun c c' => c' = g c ∧ c'.queries = c.queries ∧ Mid dst room (sP + tB (.cons v ρ) + 6) c c' ∧
        RP hb (rhp c') (mm c') u (e.eval (.cons v ρ)) (mm c' (rfp c + dst)) ∧
        OptTB tr (rhp c + (sP + tB (.cons v ρ) + 6)) c c')
      (tP + tB (.cons v ρ) + 6) (fun c => pure (some (g c))) := by
  obtain ⟨gB, hB⟩ := hB (.cons v ρ) hb (spec := spec)
  have hPB := seq_det hP (hB.mono (Pre' := fun c => c.pc = o + lp ∧
    FP (.cons v ρ) ((dst + k) :: offs) hb (dst + k + 1) (room - (k + 1)) (tB (.cons v ρ) + 6) c ∧ ∃ c₀, X c₀)
    (fun c h => ⟨h.1, FramePre.mono_head h.2.1 (by omega), let ⟨c₀, h₀⟩ := h.2.2; hX c₀ h₀⟩) (fun _ _ _ h => h) le_rfl)
    fun c _ ⟨hF, hx⟩ ⟨_, hm, hr, _⟩ => by
      obtain ⟨hF1, _, hb1, hw1, hbh1, hfit1, henv1⟩ := pre_of_mid (dst' := dst + k + 1) (room' := room - (k + 1)) hF hm (by omega) (by omega) (by omega)
      exact ⟨⟨⟨hr, hF1⟩, fun o' ho' => by rcases List.mem_cons.mp ho' with rfl | h <;> [omega; (have := hF.2.1 o' h; omega)],
        hb1, hw1, hbh1, Nat.lt_of_le_of_lt (by omega) hfit1, ⟨hv c hx hF.2.2.2.2.2.2, henv1⟩⟩, c, hx⟩
  have keyB : ∀ c, FP ρ offs hb dst room (sP + tB (.cons v ρ) + 6) c → Mid dst room sP c (gP c) →
      FD u hb (dst + k + 1) (room - (k + 1)) (tB (.cons v ρ)) (gP c) (e.eval (.cons v ρ)) (gB (gP c)) →
      Mid dst room (sP + tB (.cons v ρ)) c (gB (gP c)) ∧ SafeAll w (copyFin (dst + k + 1) dst) (gB (gP c)) ∧
      FinPost w enc u hb dst 6 (e.eval (.cons v ρ)) (gB (gP c)) (execs (copyFin (dst + k + 1) dst) (gB (gP c))) := fun c hF hm hd => by
    have hm2 := hm.trans ((Mid.ofDisc hd).widen (dst := dst) (room := room) (by omega) (by omega))
    have hpf := pre_fits (pre_of_mid hF hm2 (by omega) le_rfl le_rfl)
    have h0 := hpf.1 0 (by omega); have hk1 := hpf.1 (k + 1) (by omega)
    exact ⟨hm2, copyFin_spec (enc := enc) (dst + k + 1) hb dst _ _ (by simpa [Nat.add_assoc] using hk1.1)
      (by simpa [Nat.add_assoc] using hk1.2) (by simpa using h0.1) (by simpa using h0.2) (by have := hpf.2.2.2.1; omega) (disc_repr hd)⟩
  have hAll := seq_det hPB (straight_det (spec := spec) (w := w) (M := M) _ (by rwa [← Nat.add_assoc] : BA (o + (lp + le)) _))
    fun c _ hc ⟨⟨_, hm, _⟩, ⟨_, hd, _⟩⟩ => (keyB c hc.1 hm hd).2.1
  rw [copyFin_length] at hAll; refine ⟨_, hAll.mono (fun _ h => h) ?_ le_rfl⟩
  rintro c _ ⟨-, hF, _⟩ ⟨hpc, rfl, ⟨⟨hq1, hm, _, hTP⟩, ⟨hq2, hd, hTB⟩⟩, -⟩
  obtain ⟨k1, -, k3⟩ := keyB c hF hm hd; have hF2 := pre_of_mid hF k1 (by omega) le_rfl le_rfl
  exact ⟨hpc, rfl, by rw [execs_queries, hq2, hq1], by simpa using k3.mid k1 (by omega),
    by rw [← hm.1, ← (Mid.ofDisc hd).1]; exact k3.2.2.2.2,
    (hTP.trans (hTB.mono (by have := hm.2.2.1; omega))).trans (execs_optTB fun _ => copyFin_isTchB (dst + k + 1) dst
      (by have := hF2.2.2.2.1; have := hF2.2.2.2.2.1; have := k1.2.1; have := k1.2.2.1; omega)
      (by have := hF2.2.2.2.1; have := hF2.2.2.2.2.1; have := k1.2.1; have := k1.2.2.1; omega))⟩

local macro "LetET" F:term:max x:term:max e:term:max offs:term:max dst:term:max room:term:max
    o:term:max lx:term:max le:term:max tX:term:max tB:term:max : term =>
  `(3 ≤ $room → $F $o $lx $x $offs ($dst + 1) ($room - 1) $tX →
    $F ($o + $lx) $le $e (($dst + 1) :: $offs) ($dst + 2) ($room - 2) $tB →
    BA ($o + $lx + $le) (copyFin ($dst + 2) $dst) →
    $F $o ($lx + $le + 6) (Expr.letE $x $e) $offs $dst $room (fun ρ => $tX ρ + $tB (.cons (($x).eval ρ) ρ) + 6))

theorem ExprOKB_letE {tr : Bool} {t u : Ty S} {x : Expr O Γ t} {e : Expr O (t :: Γ) u}
    {offs : Slots} {dst room o lx le : Nat} {tX : Env Γ → Nat} {tB : Env (t :: Γ) → Nat} :
    LetET (EB tr) x e offs dst room o lx le tX tB := fun hroom hX hB hfin ρ hb _ spec _ _ => by
  obtain ⟨gX, hX⟩ := hX ρ hb (spec := spec)
  have hX' := hX.mono (Pre' := fun c => c.pc = o ∧ FP ρ offs hb dst room (tX ρ + tB (.cons (x.eval ρ) ρ) + 6) c ∧ eFW (Expr.letE x e) ρ)
    (Post' := fun c c' => c'.pc = o + lx ∧ c' = gX c ∧ (c'.queries = c.queries ∧ Mid dst room (tX ρ) c c' ∧
      SR hb c' t (x.eval ρ) (dst + 1) ∧ OptTB tr (rhp c + (tX ρ + tB (.cons (x.eval ρ) ρ) + 6)) c c'))
    (fun c h => ⟨h.1, cPre h.2.1 (Mid.refl dst room c) (by omega) (by omega), h.2.2.1⟩)
    (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, (Mid.ofDisc h.2.2.2.1).widen (dst := dst) (room := room) (by omega) (by omega),
      disc_repr h.2.2.2.1, h.2.2.2.2.mono (by omega)⟩) le_rfl
  obtain ⟨g, hg⟩ := win_bindB (k := 1) (sP := tX ρ) (tP := tX ρ) (X := fun _ => eFW (Expr.letE x e) ρ)
    le_rfl (by omega) hX' (fun _ h henv => exprFitsW_val w enc x ρ henv h.1) (fun _ h => h.2) hB hfin
  exact ⟨g, hg.mono (fun _ h => h) (by rintro _ _ _ ⟨hpc, rfl, hq, hm, hr, hT⟩; exact ⟨hpc, rfl, hq, hm.discipline le_rfl hr, hT⟩) le_rfl⟩

theorem ExprOK_letE {t u : Ty S} (x : Expr O Γ t) (e : Expr O (t :: Γ) u) offs dst room o lx le tX tB :
    LetET EO x e offs dst room o lx le tX tB :=
  fun hroom hX hB hfin => (ExprOKB_letE (tr := false) hroom (.ofOK hX) (.ofOK hB) hfin).toOK

theorem payloadCopy_spec {t : Ty S} (dst room i k hb : Nat) (v : t.denote) (c : Cfg) (hk1 : 1 ≤ k) (hkr : k < room)
    (hf : ∀ j, j < room → Fits w (dst + j) ∧ Fits w (rfp c + (dst + j))) (hwin : rfp c + dst + room ≤ hb) (_hbh : hb ≤ rhp c)
    (hi : Fits w i) (hxi : Fits w (mm c (rfp c + (dst + 1)) + i))
    (hr : RP hb (rhp c) (mm c) t v (mm c (mm c (rfp c + (dst + 1)) + i))) :
    SafeAll w (payloadCopy dst i k) c ∧ Mid dst room 0 c (execs (payloadCopy dst i k) c) ∧
    SR hb (execs (payloadCopy dst i k) c) t v (dst + k) := by
  have h1 := hf 1 (by omega); have hk' := hf k hkr
  have ex : rfp (execs (payloadCopy dst i k) c) = rfp c ∧ rhp (execs (payloadCopy dst i k) c) = rhp c ∧
      mm (execs (payloadCopy dst i k) c) = Function.update (mm c) (rfp c + (dst + k)) (mm c (mm c (rfp c + (dst + 1)) + i)) := by br_ev [payloadCopy]
  refine ⟨by simp only [regFp] at h1 hk' hxi; br_ev [payloadCopy, h1, hk', hi, hxi],
    ⟨ex.1, by rw [ex.2.1], by rw [ex.2.1]; omega, fun _ _ _ => by rw [ex.2.2, Function.update_of_ne (by omega)]⟩,
    by rw [ex.2.1, ex.2.2, ex.1, Function.update_self]; exact Repr_update w enc (Or.inl (by omega)) _ _ _ hr⟩

@[expose] def caseOptArm {t : Ty S} (e : Expr O Γ (.opt t)) (tN : Env Γ → Nat) (tSo : Env (t :: Γ) → Nat) (ρ : Env Γ) : Nat :=
  Option.elim (e.eval ρ) (tN ρ) (fun v => 15 + tSo (.cons v ρ))

theorem repr_opt_some {t : Ty S} {hb hp : Nat} {mem : Nat → Nat} {v : t.denote} {x : Nat} (h : RP hb hp mem (.opt t) (some v) x) :
    0 < x ∧ hb ≤ x ∧ x + 1 ≤ hp ∧ RP hb hp mem t v (mem x) := h
theorem repr_sum_inl {t u : Ty S} {hb hp : Nat} {mem : Nat → Nat} {a : t.denote} {x : Nat} (h : RP hb hp mem (.sum t u) (.inl a) x) :
    0 < x ∧ hb ≤ x ∧ x + 2 ≤ hp ∧ mem x = 0 ∧ RP hb hp mem t a (mem (x + 1)) := h
theorem repr_sum_inr {t u : Ty S} {hb hp : Nat} {mem : Nat → Nat} {b : u.denote} {x : Nat} (h : RP hb hp mem (.sum t u) (.inr b) x) :
    0 < x ∧ hb ≤ x ∧ x + 2 ≤ hp ∧ mem x = 1 ∧ RP hb hp mem u b (mem (x + 1)) := h

private theorem payloadBindArmB {tr : Bool} {ts tp u : Ty S} {ρ : Env Γ} {offs : Slots}
    {hb dst room oA i lB T : Nat} {x : Expr O Γ u} {es : ts.denote} {v : tp.denote}
    {body : Expr O (tp :: Γ) u} {tBody : Env (tp :: Γ) → Nat} {Q : Cfg → Prop}
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (hroom : 4 ≤ room) (hi : i ≤ 1) (ht : T = 9 + tBody (.cons v ρ) + 6)
    (hpc : BA oA (payloadCopy dst i 2))
    (hB : EB tr (oA + 9) lB body ((dst + 2) :: offs) (dst + 3) (room - 3) tBody)
    (hfin : BA (oA + 9 + lB) (copyFin (dst + 3) dst))
    (hExt : ∀ c : Cfg, SR hb c ts es (dst + 1) →
      mm c (rfp c + (dst + 1)) + i + 1 ≤ rhp c ∧ RP hb (rhp c) (mm c) tp v (mm c (mm c (rfp c + (dst + 1)) + i)))
    (hVal : eFW x ρ → EnvFitsW w enc ρ → ValFitsW w enc tp v)
    (hBFit : eFW x ρ → eFW body (.cons v ρ)) (hEval : x.eval ρ = body.eval (.cons v ρ)) :
    ∃ g : Cfg → Cfg, BlockSpec (spec := spec) w M p oA (9 + lB + 6)
      (fun c => FP ρ offs hb dst room T c ∧ eFW x ρ ∧ SR hb c ts es (dst + 1) ∧ Q c)
      (fun c c' => c' = g c ∧ c'.queries = c.queries ∧ Mid dst room T c c' ∧
        RP hb (rhp c') (mm c') u (x.eval ρ) (mm c' (rfp c + dst)) ∧ OptTB tr (rhp c + T) c c') T (fun c => pure (some (g c))) := by
  let X : Cfg → Prop := fun c => eFW x ρ ∧ SR hb c ts es (dst + 1)
  have hP0 := straight_det (spec := spec) (w := w) (M := M) (payloadCopy dst i 2) hpc; rw [payloadCopy_length] at hP0
  have hspec := fun c (hF : FP ρ offs hb dst room (9 + tBody (.cons v ρ) + 6) c) (hX : X c) =>
    let hpf := pre_fits hF; let ⟨hxh, hrx⟩ := hExt c hX.2
    payloadCopy_spec dst room i 2 hb v c (by omega) (by omega) hpf.1 hpf.2.2.2.1 hpf.2.2.2.2
      (by have := fits_one hF; unfold Fits at *; omega) (by have := hpf.2.1 0 (Nat.zero_le _); unfold Fits at *; omega) hrx
  have hP := hP0.mono (Pre' := fun c => c.pc = oA ∧ FP ρ offs hb dst room (9 + tBody (.cons v ρ) + 6) c ∧ X c)
    (Post' := fun c c' => c'.pc = oA + 9 ∧ c' = execs (payloadCopy dst i 2) c ∧ (c'.queries = c.queries ∧ Mid dst room 9 c c' ∧
      SR hb c' tp v (dst + 2) ∧ OptTB tr (rhp c + (9 + tBody (.cons v ρ) + 6)) c c'))
    (fun c ⟨hpc0, hF, hX⟩ => ⟨hpc0, (hspec c hF hX).1⟩)
    (by rintro c _ ⟨_, hF, hX⟩ ⟨hpc', rfl, _⟩; obtain ⟨_, hm, hr⟩ := hspec c hF hX
        exact ⟨hpc', rfl, execs_queries _ _, hm.mono (Nat.zero_le _), hr, execs_optTB fun _ =>
          payloadCopy_isTchB dst i 2 (by have := hF.2.2.2.1; have := hF.2.2.2.2.1; omega)
            (by have := hF.2.2.2.1; have := hF.2.2.2.2.1; omega) (by have := (hExt c hX.2).1; omega)⟩) le_rfl
  obtain ⟨g, hg⟩ := win_bindB (k := 2) (sP := 9) (tP := 9) (X := X) (by omega) (by omega) hP
    (fun _ hX henv => hVal hX.1 henv) (fun _ hX => hBFit hX.1) hB hfin
  exact ⟨g, hg.mono (fun _ ⟨hpc0, hF, hfit, hr, _⟩ => ⟨hpc0, ht ▸ hF, hfit, hr⟩)
    (fun _ _ _ ⟨hpc', h1, h2, hm, hr, hT⟩ => ⟨hpc', h1, h2, ht ▸ hm, hEval ▸ hr, ht ▸ hT⟩) (by omega)⟩

local macro "CaseOptT" F:term:max e:term:max n:term:max s:term:max offs:term:max dst:term:max room:term:max
    o:term:max ls:term:max ln:term:max lsb:term:max tE:term:max tN:term:max tSo:term:max : term =>
  `(4 ≤ $room → $F $o $ls $e $offs ($dst + 1) ($room - 1) $tE → BA ($o + $ls) (iteHead $dst) →
    BrLt ($o + ($ls + 4)) ($o + ($ls + 4) + $ln + 2) → $F ($o + ($ls + 4) + 1) $ln $n $offs $dst $room $tN →
    Jmp ($o + ($ls + 4) + 1 + $ln) ($o + ($ls + 4) + ($ln + 2 + (9 + $lsb + 6))) →
    BA ($o + ($ls + 4) + $ln + 2) (payloadCopy $dst 0 2) →
    $F ($o + ($ls + 4) + $ln + 2 + 9) $lsb $s (($dst + 2) :: $offs) ($dst + 3) ($room - 3) $tSo →
    BA ($o + ($ls + 4) + $ln + 2 + 9 + $lsb) (copyFin ($dst + 3) $dst) →
    $F $o ($ls + 4 + ($ln + 2 + (9 + $lsb + 6))) (Expr.caseOpt $e $n $s) $offs $dst $room
      (fun ρ => $tE ρ + (4 + (caseOptArm $e $tN $tSo ρ + 2))))

theorem ExprOKB_caseOpt {tr : Bool} {t u : Ty S} {e : Expr O Γ (.opt t)} {n : Expr O Γ u} {s : Expr O (t :: Γ) u}
    {offs : Slots} {dst room o ls ln lsb : Nat} {tE tN : Env Γ → Nat} {tSo : Env (t :: Γ) → Nat} :
    CaseOptT (EB tr) e n s offs dst room o ls ln lsb tE tN tSo := fun hroom hS hhead hbr hN hj hpc hB hfin => by
  refine iteHead_caseGenB (by omega) (fun _ h => h.1) hS hhead hbr hj ?_ ?_
  · intro ρ hb _ spec _ _; rcases hev : e.eval ρ with _ | v
    · exact arm_of_okB hN (by simp [caseOptArm, hev]) (fun h => by simp only [exprFitsW, hev] at h; exact h.2) (by simp [Expr.eval, hev])
    · exact vac_arm hr (have := (repr_opt_some hr).1; omega)
  · intro ρ hb _ spec _ _; rcases hev : e.eval ρ with _ | v
    · exact vac_arm hr (have : _ = 0 := hr; omega)
    · exact payloadBindArmB (ts := .opt t) (es := some v) (v := v) hroom (by omega)
        (by simp [caseOptArm, hev]; omega) hpc hB hfin
        (fun _ hr => let ⟨_, _, hxh, hrx⟩ := repr_opt_some hr; ⟨by omega, by simpa using hrx⟩)
        (fun hfit henv => by have h1 := exprFitsW_val w enc e ρ henv hfit.1; rwa [hev] at h1)
        (fun hfit => by simp only [exprFitsW, hev] at hfit; exact hfit.2) (by simp [Expr.eval, hev])

theorem ExprOK_caseOpt {t u : Ty S} (e : Expr O Γ (.opt t)) (n : Expr O Γ u) (s : Expr O (t :: Γ) u)
    offs dst room o ls ln lsb tE tN tSo : CaseOptT EO e n s offs dst room o ls ln lsb tE tN tSo :=
  fun hroom hS hhead hbr hN hj hpc hB hfin =>
    (ExprOKB_caseOpt (tr := false) hroom (.ofOK hS) hhead hbr (.ofOK hN) hj hpc (.ofOK hB) hfin).toOK

@[expose] def caseSumArm {t u : Ty S} (e : Expr O Γ (.sum t u)) (tL : Env (t :: Γ) → Nat) (tR : Env (u :: Γ) → Nat) (ρ : Env Γ) : Nat :=
  match e.eval ρ with | .inl a => 15 + tL (.cons a ρ) | .inr b => 15 + tR (.cons b ρ)

local macro "CaseSumT" F:term:max e:term:max l:term:max r:term:max offs:term:max dst:term:max room:term:max
    o:term:max ls:term:max ll:term:max lr:term:max tE:term:max tL:term:max tR:term:max : term =>
  `(4 ≤ $room → $F $o $ls $e $offs ($dst + 1) ($room - 1) $tE → BA ($o + $ls) (sumHead $dst) →
    BrLt ($o + ($ls + 7)) ($o + ($ls + 7) + (9 + $ll + 6) + 2) →
    BA ($o + ($ls + 7) + 1) (payloadCopy $dst 1 2) →
    $F ($o + ($ls + 7) + 1 + 9) $ll $l (($dst + 2) :: $offs) ($dst + 3) ($room - 3) $tL →
    BA ($o + ($ls + 7) + 1 + 9 + $ll) (copyFin ($dst + 3) $dst) →
    Jmp ($o + ($ls + 7) + 1 + (9 + $ll + 6)) ($o + ($ls + 7) + ((9 + $ll + 6) + 2 + (9 + $lr + 6))) →
    BA ($o + ($ls + 7) + (9 + $ll + 6) + 2) (payloadCopy $dst 1 2) →
    $F ($o + ($ls + 7) + (9 + $ll + 6) + 2 + 9) $lr $r (($dst + 2) :: $offs) ($dst + 3) ($room - 3) $tR →
    BA ($o + ($ls + 7) + (9 + $ll + 6) + 2 + 9 + $lr) (copyFin ($dst + 3) $dst) →
    $F $o ($ls + 7 + ((9 + $ll + 6) + 2 + (9 + $lr + 6))) (Expr.caseSum $e $l $r) $offs $dst $room
      (fun ρ => $tE ρ + (7 + (caseSumArm $e $tL $tR ρ + 2))))

theorem ExprOKB_caseSum {tr : Bool} {t u v : Ty S} {e : Expr O Γ (.sum t u)} {l : Expr O (t :: Γ) v}
    {r : Expr O (u :: Γ) v} {offs : Slots} {dst room o ls ll lr : Nat} {tE : Env Γ → Nat}
    {tL : Env (t :: Γ) → Nat} {tR : Env (u :: Γ) → Nat} :
    CaseSumT (EB tr) e l r offs dst room o ls ll lr tE tL tR :=
  fun hroom hS hhead hbr hpcL hL hfinL hj hpcR hR hfinR => by
    have hSumB : ∀ (ρ : Env Γ) (hb : Nat) (c : Cfg), SR hb c (.sum t u) (e.eval ρ) (dst + 1) →
        mm c (rfp c + (dst + 1)) + 2 ≤ rhp c := fun ρ _ _ hr => by
      rcases hev : e.eval ρ with a | b <;> rw [hev] at hr; exact (repr_sum_inl hr).2.2.1; exact (repr_sum_inr hr).2.2.1
    refine caseGenB (dec := fun mem fp => mem (mem (fp + (dst + 1)))) (by omega) (fun _ h => h.1) hS hhead rfl
      (sumHead_facts dst)
      (fun ρ hb c hF hr => let hpf := pre_fits hF; have := hSumB ρ hb c hr
        sumHead_safe dst _ (hpf.1 1 (by omega)).1 (hpf.1 1 (by omega)).2
          (by have := fits_one hF; unfold Fits at *; omega) (by have := hpf.2.1 0 (Nat.zero_le _); unfold Fits at *; omega))
      (fun _ ρ hb c hF hr => sumHead_isTchB dst (by have := hF.2.2.2.1; have := hF.2.2.2.2.1; omega)
        (by have := hSumB ρ hb c hr; omega)) hbr ?_ hj ?_
    · intro ρ hb _ spec _ _; rcases hev : e.eval ρ with a | b
      · exact payloadBindArmB (ts := .sum t u) (es := .inl a) (v := a) hroom le_rfl (by simp [caseSumArm, hev]; omega) hpcL hL hfinL
          (fun _ hr => let ⟨_, _, hxh, _, hrx⟩ := repr_sum_inl hr; ⟨by omega, hrx⟩)
          (fun hfit henv => by have h1 := exprFitsW_val w enc e ρ henv hfit.1; rwa [hev] at h1)
          (fun hfit => by simp only [exprFitsW, hev] at hfit; exact hfit.2) (by simp [Expr.eval, hev])
      · exact vac_arm hr (have := (repr_sum_inr hr).2.2.2.1; omega)
    · intro ρ hb _ spec _ _; rcases hev : e.eval ρ with a | b
      · exact vac_arm hr (have := (repr_sum_inl hr).2.2.2.1; omega)
      · exact payloadBindArmB (ts := .sum t u) (es := .inr b) (v := b) hroom le_rfl (by simp [caseSumArm, hev]; omega) hpcR hR hfinR
          (fun _ hr => let ⟨_, _, hxh, _, hrx⟩ := repr_sum_inr hr; ⟨by omega, hrx⟩)
          (fun hfit henv => by have h1 := exprFitsW_val w enc e ρ henv hfit.1; rwa [hev] at h1)
          (fun hfit => by simp only [exprFitsW, hev] at hfit; exact hfit.2) (by simp [Expr.eval, hev])

theorem ExprOK_caseSum {t u v : Ty S} (e : Expr O Γ (.sum t u)) (l : Expr O (t :: Γ) v) (r : Expr O (u :: Γ) v)
    offs dst room o ls ll lr tE tL tR : CaseSumT EO e l r offs dst room o ls ll lr tE tL tR :=
  fun hroom hS hhead hbr hpcL hL hfinL hj hpcR hR hfinR =>
    (ExprOKB_caseSum (tr := false) hroom (.ofOK hS) hhead hbr hpcL (.ofOK hL) hfinL hj hpcR (.ofOK hR) hfinR).toOK

theorem ExprOK.arm {t : Ty S} {o len : Nat} {e : Expr O Γ t} {offs : Slots}
    {dst room : Nat} {time : Env Γ → Nat} (h : ExprOK w M enc p o len e offs dst room time)
    (ρ : Env Γ) (hb : Nat) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] :
    ∃ g : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := spec) w M p o len
        (fun c => FramePre w enc ρ offs hb dst room (time ρ) c ∧ exprFitsW w enc e ρ)
        (fun c c' => c' = g c ∧ c'.queries = c.queries ∧ Mid dst room (time ρ) c c' ∧
          Interface.Repr w enc hb (c'.data.regs regHp) c'.data.mem t (e.eval ρ)
            (c'.data.mem (c.data.regs regFp + dst)))
        (time ρ) (fun c => pure (some (g c))) := by
  obtain ⟨g, hg⟩ := h ρ hb (spec := spec)
  refine ⟨g, hg.mono (fun _ h => h) ?_ le_rfl⟩
  rintro c c' _ ⟨hpc, h1, h2, hd⟩
  exact ⟨hpc, h1, h2, Mid.ofDisc hd, hd.2.2.2.1⟩

end Templates
end Computational.Proofs.WordRAM.Compile.Templates.Branch
