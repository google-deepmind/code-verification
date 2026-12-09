/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.MacroWord  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Native  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqQueryTight  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqTagCap  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqQuerySer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.DesSlope  -- proof-setup: allow-public-import ndesSlopeTD appears in statements
public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import

/-!
# Touched-address sidecar for Word-RAM query compilers, guards, and native query serializers
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Queries

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMStep RAMInstr RAMBinOp
  Fits wordsFor packBits wordBits writeWords ramStep ramStepWithin)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface SigCodec AtomicSort pqAtomicSig atomicSig
  AtomicSymOp AtomicGroupOp AtomicSpqrKemOp AtomicCurveCheckOp CKATag PRNGTag OTCCATag FSAEADTag
  SMTag SMTagDF)
open _root_.SignalPqxdh.Costed (AuthPTag sigAndDdhOracle)
open _root_.SessionPrim (SessOp)
open Computational.Proofs.WordRAM.RamLib.Run (runIn runInK InR runIn_eq_ite
  mem_support_ramStep_of_ramStepWithin)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (queryCfg queryIn ramStep_query)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots wireSpec AnsPred)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs straight_spec loadSlot storeSlot)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono det_seq)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (AnsBits CompOKGAt)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen blockAt_cast)
open Computational.Proofs.WordRAM.Compile.QueryG (regD regQ qSeg1 qSeg1_length qSeg1_exec
  qSeg1_safe TailPre qEnc aEnc framePre_head unpackWords_writeWords_take wordsAt_writeWords
  queryCfg_regs_ne queryCfg_regs_outLen)
open Computational.Proofs.WordRAM.Compile.QueryGN (qSeg3N codeQueryN qSeg3N_exec qSeg3N_safe)
open Computational.Proofs.WordRAM.Compile.QueryTight (AGuardTagOK AGuardOK.atTag)
open Computational.Proofs.WordRAM.Compile.LenGuard (lenGuardBlk lenGuardOK)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqGuardD pqGuardK pqLenGuardBlk)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere supportWhere_mono
  mem_supportWhere_bind)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.DesCost (ndesTD)
open Computational.Proofs.WordRAM.Native.DesSlope (ndes_slope_cost ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.SerI (SerKeepN)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge nwRegs_regC_regQ
  regX_ne_regHp keep_regFp noListLay_of_layNoNat)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer regQ_ge_13)
open Computational.Proofs.WordRAM.Native.SessLay (adm)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow InstrTouchedBelow
  InstrsTouchedBelow BlockTouched)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (runInOrHalt runInOrHaltK
  runInOrHalt_out runInOrHalt_deadline runInOrHalt_step runInOrHalt_sub mem_supportWhere_obind
  BlockHaltTouchedWhere BlockExitsHaltTouchedWhere blockExitsHaltTouchedWhere_of_det
  simple_blockExitsHaltTouchedWhere blockExitsHaltTouchedWhere_seq PrimOKCHT QueryCodeOKOnHT)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (SerFOKT)
open Computational.Proofs.WordRAM.Compile.Touched.Native (NSerIT DesFOKNT nserPrefixed_t
  nserUnit_t nserBool_t nserNat_t nserBase_t nserProd_t nserOpt_t nserSum_t nwSer_serFOKT_of
  ndes_desFOKNT ndes_desFOKNT')

/-! ## 1. Answer-guard contracts (`AGuardTagHT`) -/

section Guards

@[expose] def isControlOrHalt {r : Nat} : RAMInstr r → Bool
  | .const _ _ | .copy _ _ | .bin _ _ _ _ | .jump _ | .branch _ _ | .rand _ _ | .halt _ _ => true
  | _ => false

section ControlLemmas

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}

private theorem ramStep_next_touched_of_controlOrHalt {w : Nat} {M : RAMMacros} {p : RAMProgram r}
    {c c₁ : RAMCfg r} {instr : RAMInstr r} (hp : p[c.pc]? = some instr)
    (hctrl : isControlOrHalt instr = true)
    (hs : RAMStep.next c₁ ∈ support (ramStep (spec := spec) w M p c)) : c₁.touched = c.touched := by
  cases instr with
  | const _ _ | bin _ _ _ _ =>
    simp only [ramStep, hp] at hs; split_ifs at hs <;> simp at hs; cases hs; rfl
  | halt _ _ => simp only [ramStep, hp] at hs; split_ifs at hs <;> simp at hs
  | copy _ _ | jump _ | branch _ _ =>
    simp only [ramStep, hp, support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hs; subst hs; rfl
  | rand _ _ =>
    simp only [ramStep, hp] at hs; obtain ⟨_, -, hv⟩ := (mem_support_bind_iff _ _ _).1 hs
    split_ifs at hv <;> simp at hv; cases hv; rfl
  | load _ _ | store _ _ | query _ _ _ _ | «macro» _ _ _ _ _ => simp [isControlOrHalt] at hctrl

theorem controlOrHalt_blockTouched {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o : Nat}
    (blk : List (RAMInstr r)) (hblk : BlockAt p o blk) (hctrl : blk.all isControlOrHalt = true) :
    BlockTouched (spec := spec) w M p o blk.length (fun _ => True) (fun _ => 0) := by
  suffices h : ∀ (Td : Nat) (c c' : RAMCfg r),
      some c' ∈ support (runIn (spec := spec) w M p o (o + blk.length) Td c) →
      c'.touched = c.touched by
    intro Td c c' _ hc' a ha; rw [h Td c c' hc'] at ha; simp at ha
  intro Td c
  induction hn : Td - c.time using Nat.strong_induction_on generalizing c with
  | _ _ ih =>
    intro c' hc'; rw [runIn_eq_ite] at hc'; split_ifs at hc' with hR hT
    · obtain ⟨s, hs, hk⟩ := (mem_support_bind_iff _ _ _).1 hc'
      cases s with
      | next c₁ =>
        simp only [runInK] at hk; split_ifs at hk with ht
        · obtain ⟨hst, -⟩ := mem_support_ramStep_of_ramStepWithin w M Td p c c₁ hs
          have hidx : c.pc - o < blk.length := by simp only [InR] at hR; omega
          have hp : p[c.pc]? = some blk[c.pc - o] := by
            have hb := hblk (c.pc - o) hidx
            rw [show o + (c.pc - o) = c.pc by simp only [InR] at hR; omega] at hb
            simpa [List.getElem?_eq_getElem hidx] using hb
          exact (ih (Td - c₁.time) (by omega) c₁ rfl c' hk).trans
            (ramStep_next_touched_of_controlOrHalt hp (List.all_eq_true.1 hctrl _ (List.getElem_mem hidx)) hst)
        · simp at hk
      | halt _ _ | fault => simp [runInK] at hk
    · simp at hc'
    · simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'; subst hc'; rfl

end ControlLemmas

@[expose] def AGuardTagHT {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : Nat) (M : RAMMacros) (A : AnsPred I)
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (g : I.Tag) (p : RAMProgram numRegs) (o len : Nat) (qlen out outLen : Fin numRegs)
    (tG : Nat → Nat) : Prop :=
  AGuardTagOK w M A g p o len qlen out outLen tG ∧
  ∀ (x : (I.dom g).denote) (y : (I.cod g).denote), P ⟨g, x⟩ y →
    (A g x y → BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p o len
      (fun c => AnsBits w out outLen c (aEnc I g x y) ∧ c.data.regs qlen = (qEnc I g x).length)
      (fun _ => 0)) ∧
    (¬ A g x y → ∀ (Td : Nat) (c : RAMCfg numRegs), c.pc = o →
      AnsBits w out outLen c (aEnc I g x y) → c.data.regs qlen = (qEnc I g x).length →
      ∀ res, some res ∉ supportWhere P (runInOrHalt (spec := wireSpec I) w M p o (o + len) Td c))

theorem AGuardTagHT.mono_P {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    {P P' : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    (hPP : ∀ q a, P' q a → P q a) {w : Nat} {M : RAMMacros} {A : AnsPred I}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {g : I.Tag} {p : RAMProgram numRegs} {o len : Nat} {qlen out outLen : Fin numRegs}
    {tG : Nat → Nat} (h : AGuardTagHT P w M A g p o len qlen out outLen tG) :
    AGuardTagHT P' w M A g p o len qlen out outLen tG :=
  ⟨h.1, fun x y hP' => ⟨fun hA => ((h.2 x y (hPP _ _ hP')).1 hA).mono_P hPP,
    fun hnA Td c hpc hAns hq res hres =>
      (h.2 x y (hPP _ _ hP')).2 hnA Td c hpc hAns hq res (supportWhere_mono hPP _ hres)⟩⟩

open Classical in
theorem AGuardTagHT.iff_tag {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : Nat} {M : RAMMacros} {A_g A : AnsPred I}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {g : I.Tag} {p : RAMProgram numRegs} {o len : Nat} {qlen out outLen : Fin numRegs}
    {tG : Nat → Nat} (hAg : ∀ x y, A_g g x y ↔ A g x y)
    (h : AGuardTagHT P w M A_g g p o len qlen out outLen tG) :
    AGuardTagHT P w M A g p o len qlen out outLen tG :=
  ⟨fun x y {_ spec} _ _ => let ⟨gG, hGB⟩ := h.1 x y (spec := spec)
    ⟨gG, hGB.congr_f (fun _ _ => by simp [hAg x y])⟩,
   fun x y hP => ⟨fun hA => (h.2 x y hP).1 ((hAg x y).2 hA),
    fun hnA => (h.2 x y hP).2 (mt (hAg x y).1 hnA)⟩⟩

open Classical in
private theorem aGuardTagHT_of_controlOrHalt {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S T} (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : Nat} {M : RAMMacros} {A : AnsPred I}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {g : I.Tag} {p : RAMProgram numRegs} {o : Nat} (blk : List (RAMInstr numRegs))
    {qlen out outLen : Fin numRegs} {tG : Nat → Nat}
    (hOK : AGuardTagOK w M A g p o blk.length qlen out outLen tG)
    (hblk : BlockAt p o blk) (hctrl : blk.all isControlOrHalt = true)
    (hPA : ∀ x y, P ⟨g, x⟩ y → A g x y) :
    AGuardTagHT P w M A g p o blk.length qlen out outLen tG :=
  ⟨hOK, fun x y hP => ⟨fun hAy => let ⟨gG, hGB⟩ := hOK x y (spec := wireSpec I)
    blockExitsHaltTouchedWhere_of_det
      (hGB.congr_f (f' := fun c => pure (some (gG c))) (fun _ _ => by simp [hAy]))
      ((controlOrHalt_blockTouched (spec := wireSpec I) blk hblk hctrl).mono
        (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)) (fun _ _ hc => hc),
    fun hnA => absurd (hPA x y hP) hnA⟩⟩

theorem lenGuardTagOK_HT {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : Nat} {M : RAMMacros} {A : AnsPred I}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {g : I.Tag} {p : RAMProgram numRegs} {o B : Nat} {qlen out outLen d k : Fin numRegs}
    (ansLen : ∀ g' : I.Tag, (I.dom g').denote → (I.cod g').denote → Nat)
    (hA : ∀ g' x y, A g' x y ↔ ansLen g' x y ≤ B)
    (hsplit : ∀ g' x y, (aEnc I g' x y).length = (qEnc I g' x).length + ansLen g' x y)
    (hB : Fits w B) (hblk : BlockAt p o (lenGuardBlk o B qlen outLen d k))
    (hdk : d ≠ k) (hfp : regFp ≠ d ∧ regFp ≠ k) (hhp : regHp ≠ d ∧ regHp ≠ k)
    (hout : out ≠ d ∧ out ≠ k) (hol : outLen ≠ d ∧ outLen ≠ k) (hql : qlen ≠ d ∧ qlen ≠ k)
    (hPA : ∀ x y, P ⟨g, x⟩ y → A g x y) :
    AGuardTagHT P w M A g p o 5 qlen out outLen (fun _ => 4) :=
  aGuardTagHT_of_controlOrHalt P (lenGuardBlk o B qlen outLen d k)
    (AGuardOK.atTag (lenGuardOK ansLen hA hsplit hB hblk hdk hfp hhp hout hol hql) g) hblk rfl hPA

end Guards

/-! ## 2. Core query compilers (`QueryGN`) -/

section CoreCompilers

@[expose] def PrimOKCOnHT {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {d u : Ty S} (Qx : d.denote → Prop) (w : Nat) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) (g : Gen) (len req : Nat)
    (cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u) (Y : d.denote → Nat) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∀ Δ : List (Ty S), ∃ time : Env (d :: Δ) → Nat, (∀ x ρ, time (.cons x ρ) ≤ Y x) ∧
    ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : Nat), req ≤ room →
      BlockAt p o (g offs dst o) → ∀ (x : d.denote), Qx x → ∀ (ρ : Env Δ) (hb : Nat),
        (∃ F, CompOKGAt w M enc A p o len (cmP Δ) offs dst room time (.cons x ρ) hb F) ∧
        BlockHaltTouchedWhere (spec := wireSpec I) P w M p o len
          (fun c => FramePre w enc (.cons x ρ) offs hb dst room (time (.cons x ρ)) c ∧
            compFitsW w enc A (cmP Δ) (.cons x ρ))
          (fun c => c.data.regs regHp + time (.cons x ρ))

theorem PrimOKCOnHT.mono_time {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {d u : Ty S} {Qx : d.denote → Prop} {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {g : Gen} {len req : Nat}
    {cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u} {Y Y' : d.denote → Nat}
    (h : PrimOKCOnHT P Qx w M enc A g len req cmP Y) (hY : ∀ x, Y x ≤ Y' x) :
    PrimOKCOnHT P Qx w M enc A g len req cmP Y' :=
  ⟨h.1, fun Δ => let ⟨time, hb, ok⟩ := h.2 Δ; ⟨time, fun x ρ => (hb x ρ).trans (hY x), ok⟩⟩

theorem PrimOKCHT.toOn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {d u : Ty S} {Qx : d.denote → Prop} {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {g : Gen} {len req : Nat}
    {cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u} {Y : d.denote → Nat}
    (h : PrimOKCHT P w M enc A g len req cmP Y) : PrimOKCOnHT P Qx w M enc A g len req cmP Y :=
  ⟨h.1, fun Δ => let ⟨time, hb, ok⟩ := h.2 Δ
    ⟨time, hb, fun p offs dst room o hr hblk x _ ρ hb0 =>
      let hok := ok p offs dst room o hr hblk; ⟨hok.1 (.cons x ρ) hb0, hok.2 (.cons x ρ) hb0⟩⟩⟩

@[expose] def QueryCodeOKArgOnHT {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (B : Nat) (U : (g : I.Tag) → (I.dom g).denote → Prop)
    (qc : QueryCode I) : Prop :=
  ∀ g, PrimOKCOnHT (O := O) P (U g) w M enc A (qc.gQ g) (qc.lQ g) (qc.rQ g)
    (fun _ => Comp.query g (.var .zero)) (fun x => B * I.qCost g + qc.XQ g x)

open Classical in
theorem QueryCodeOKOnHT.toArgOn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {B : Nat} {U : I.Tag → Prop} {qc : QueryCode I}
    (hlen : ∀ g offs dst o, (qc.gQ g offs dst o).length = qc.lQ g)
    (h : QueryCodeOKOnHT (O := O) P w M enc A B U qc) :
    QueryCodeOKArgOnHT (O := O) P w M enc A B (fun g _ => U g) qc := fun g =>
  if hg : U g then PrimOKCHT.toOn (h g hg)
  else ⟨hlen g, fun _ => ⟨fun _ => 0, fun _ _ => Nat.zero_le _, fun _ _ _ _ _ _ _ _ hx => absurd hx hg⟩⟩

theorem mem_supportWhere_query_inr {ι : Type} {spec : OracleSpec ι}
    (P : ∀ q : spec.Domain, spec.Range q → Prop) (q : spec.Domain) (a : spec.Range q) :
    a ∈ supportWhere P (query (spec := unifSpec + spec) (.inr q) :
      OracleComp (unifSpec + spec) (spec.Range q)) ↔ P q a := by
  change (a ∈ ⋃ (y : spec.Range q) (_ : P q y),
    supportWhere P (pure y : OracleComp (unifSpec + spec) (spec.Range q))) ↔ P q a; simp

theorem queryCfg_touchedBelow {ι : Type} {spec : OracleSpec ι}
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {r w B : Nat}
    {c : RAMCfg r} {ptr len out outLen : Fin r} {q : spec.Domain} {a : spec.Range q}
    (h1 : c.data.regs ptr + wordsFor w (c.data.regs len) ≤ B)
    (h2 : c.data.regs out +
      (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q' : spec.Domain, spec.Range q'))).length ≤ B) :
    TouchedBelow B c (queryCfg w c ptr len out outLen q a) := fun x hx => by
  simp only [queryCfg, Finset.mem_sdiff, Finset.mem_union, Finset.mem_Ico] at hx
  rcases hx with ⟨(hcx | _) | _, hnc⟩; exact absurd hcx hnc; omega; omega

section TailAndHead

variable {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

theorem queryTailN_exitsHT
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {p : RAMProgram numRegs} {oG lG lD hb dst : Nat} {tG tD : Nat → Nat}
    (hw : 0 < w) (g : I.Tag) (x : (I.dom g).denote) (a : (I.cod g).denote)
    (hP : P ⟨g, x⟩ a) (hA : A g x a)
    (hG : AGuardTagHT P w M A g p oG lG regQ regC regT tG) (hS3 : BlockAt p (oG + lG) qSeg3N)
    {Keep : Fin numRegs → Prop} (hKfp : Keep regFp) {In : List Bool → (I.cod g).denote → Prop}
    (hD : DesFOKNT (spec := wireSpec I) w M enc p (oG + (lG + 4)) lD hb regC regQ regT regX Keep
      (I.cod g) tD In)
    (hS4 : BlockAt p (oG + (lG + 4 + lD)) (storeSlot regX regD dst))
    (bs : List Bool) (hIn : In bs a) (hsplit : aEnc I g x a = qEnc I g x ++ bs) :
    BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p oG (lG + 4 + lD + 3)
      (TailPre w (aEnc I g x a) (qEnc I g x) hb dst (tD bs.length))
      (fun qc => qc.data.regs regC + (aEnc I g x a).length + tD bs.length) := by
  have hlen : (aEnc I g x a).length = (qEnc I g x).length + bs.length := by rw [hsplit, List.length_append]
  have hPk := DslWordCodecProofs.packBits_length_le hw (aEnc I g x a)
  obtain ⟨gG, hGB⟩ := hG.1 x a (spec := wireSpec I)
  have hGS := block_mono (hGB.congr_f (f' := fun c => pure (some (gG c))) (fun _ _ => by simp [hA]))
    (Pre' := TailPre w (aEnc I g x a) (qEnc I g x) hb dst (tD bs.length))
    (Post' := fun c c' => (c' = gG c ∧ c'.data.mem = c.data.mem ∧ c'.data.regs regFp = c.data.regs regFp ∧
      c'.data.regs regHp = c.data.regs regHp ∧ c'.data.regs regC = c.data.regs regC ∧
      c'.data.regs regT = c.data.regs regT ∧ c'.data.regs regQ = c.data.regs regQ) ∧
      TailPre w (aEnc I g x a) (qEnc I g x) hb dst (tD bs.length) c)
    (fun _ _ hc => ⟨hc.1, hc.2.1⟩) (fun _ _ _ hc _ h => ⟨⟨h.1, h.2.2⟩, hc⟩) le_rfl
  have hGT := (((hG.2 x a hP).1 hA).mono
    (Pre₂ := TailPre w (aEnc I g x a) (qEnc I g x) hb dst (tD bs.length))
    (fun _ _ hc => ⟨hc.1, hc.2.1⟩) (fun _ _ _ => le_rfl)).toBlockHaltTouchedWhere
  have h12_spec := det_seq hGS (straight_spec (spec := wireSpec I) w M p qSeg3N (oG + lG) hS3)
    (fun _ _ _ _ ⟨⟨_, _, _, hhp, hC, hT, _⟩, ⟨hTl, _, _⟩, _, hC0, _, _, _, hFit⟩ =>
      qSeg3N_safe _ (by omega) (Phase.fits_mono (by omega) hFit))
  have h12_tch := blockExitsHaltTouchedWhere_seq hGS hGT
    (simple_blockExitsHaltTouchedWhere (spec := wireSpec I) (P := P) (w := w) (M := M) (p := p) qSeg3N
      (Pre := fun _ => True) (B := fun _ => 0) hS3 rfl (fun _ _ _ => by simp [qSeg3N, InstrsTouchedBelow, InstrTouchedBelow]))
    (fun _ _ h => h) (fun _ _ _ => le_rfl) (fun _ _ _ _ _ _ _ => ⟨trivial, le_rfl⟩)
  obtain ⟨gD, hDB⟩ := hD.1 (qEnc I g x) bs a hIn
  have hMidD : ∀ c, ((gG c = gG c ∧ (gG c).data.mem = c.data.mem ∧ (gG c).data.regs regFp = c.data.regs regFp ∧
      (gG c).data.regs regHp = c.data.regs regHp ∧ (gG c).data.regs regC = c.data.regs regC ∧
      (gG c).data.regs regT = c.data.regs regT ∧ (gG c).data.regs regQ = c.data.regs regQ) ∧
      TailPre w (aEnc I g x a) (qEnc I g x) hb dst (tD bs.length) c) →
      Compile.QueryGN.DesFPreN w hb regC regQ regT (tD bs.length) (qEnc I g x) bs (execs qSeg3N (gG c)) ∧
      (execs qSeg3N (gG c)).data.regs regHp = c.data.regs regC + (aEnc I g x a).length := fun c h => by
    obtain ⟨⟨-, hm, _, hhp, hC, hT, hQ⟩, ⟨hTl, hW, _⟩, hQ0, _, hb0, _, _, hFit⟩ := h
    obtain ⟨hHp3, hC3, hT3, hQ3, -, hM3⟩ := qSeg3N_exec (gG c)
    exact ⟨⟨by rw [hQ3, hQ, hQ0], by rw [hT3, hT, hQ, hQ0, hTl]; omega,
      by rw [hM3, hC3, hm, hC, ← hsplit]; exact hW, by rw [hC3, hHp3, hC, hT, hTl, ← hsplit]; omega,
      hb0, by rw [hHp3, hC, hT]; omega, by rw [hHp3, hC, hT, hTl]; exact hFit⟩, by rw [hHp3, hC, hT, hTl]⟩
  have h123_spec := det_seq h12_spec hDB (fun c _ _ _ ⟨h1, _, _⟩ => (hMidD c h1).1)
  have h123_tch := blockExitsHaltTouchedWhere_seq h12_spec h12_tch.toBlockHaltTouchedWhere
    (blockExitsHaltTouchedWhere_of_det (P := P) hDB (hD.2 (qEnc I g x) bs a hIn) (fun _ _ hc => hc))
    (fun _ _ h => h) (fun _ _ _ => Nat.zero_le _)
    (fun c _ _ _ _ _ ⟨h1, e2, _⟩ => by subst e2; let ⟨hP3, hHp3⟩ := hMidD c h1; exact ⟨hP3, by rw [hHp3]⟩)
  have hS4_tch := simple_blockExitsHaltTouchedWhere (spec := wireSpec I) (P := P) (w := w) (M := M) (p := p)
    (storeSlot regX regD dst) (Pre := fun c₃ => c₃.data.regs regFp + dst < c₃.data.regs regHp)
    (B := fun c₃ => c₃.data.regs regHp) hS4 rfl (fun _ _ hlt => by
      simp [storeSlot, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, RAMBinOp.eval,
        Function.update, regD, regFp, regHp] at hlt ⊢; omega)
  simpa [qSeg3N, storeSlot, Nat.add_assoc] using blockExitsHaltTouchedWhere_seq h123_spec
    h123_tch.toBlockHaltTouchedWhere hS4_tch (fun _ _ h => h) (fun _ _ _ => le_rfl)
    (fun c _ _ _ _ _ ⟨⟨⟨⟨_, _, hfp, _, hC, hT, _⟩, ⟨hTl, _, _⟩, _, _, _, hbhp, hfd, _⟩, _, _⟩, rfl, _, hle, hle', _, _, hK⟩ => by
      obtain ⟨hHp3, -, -, -, hFp3, -⟩ := qSeg3N_exec (gG c)
      rw [hHp3, hC, hT] at hle; rw [hHp3, hC, hT, hTl] at hle'
      exact ⟨by rw [hK _ hKfp, hFp3, hfp]; omega, hle'⟩)

theorem queryAfterHead_exitsHT
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : Nat} {M : RAMMacros} {A : AnsPred I} {p : RAMProgram numRegs}
    {oQ lG lK : Nat} {tG : Nat → Nat} {PreQ : RAMCfg numRegs → Prop} {g : I.Tag}
    {PreK : (I.cod g).denote → RAMCfg numRegs → Prop} {BK : (I.cod g).denote → RAMCfg numRegs → Nat}
    {B : RAMCfg numRegs → Nat} (x : (I.dom g).denote) (hlGK : lG ≤ lK)
    (hIQ : p[oQ]? = some (.query regHp regQ regC regT))
    (hfit : ∀ c, PreQ c → Fits w (c.data.regs regHp + wordsFor w (c.data.regs regQ)))
    (hin : ∀ c, PreQ c → ∃ rest, queryIn (spec := wireSpec I) w c regHp regQ = some (⟨g, x⟩, rest))
    (hqlen : ∀ c, PreQ c → c.data.regs regQ = (qEnc I g x).length)
    (hG : AGuardTagHT P w M A g p (oQ + 1) lG regQ regC regT tG)
    (hK : ∀ a, P ⟨g, x⟩ a → A g x a →
      BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (oQ + 1) lK (PreK a) (BK a))
    (hqTch : ∀ c a, c.pc = oQ → PreQ c → P ⟨g, x⟩ a → A g x a →
      c.data.regs regHp + wordsFor w (c.data.regs regQ) ≤ B c ∧
      c.data.regs regC + (packBits w (aEnc I g x a)).length ≤ B c)
    (hpreK : ∀ c a, c.pc = oQ → PreQ c → P ⟨g, x⟩ a → A g x a →
      let qc := queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a
      PreK a qc ∧ BK a qc ≤ B c) :
    BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p oQ (1 + lK) PreQ B := by
  intro Td c res hpc hc hres
  have hR : InR oQ (oQ + (1 + lK)) c.pc := by simp only [InR]; omega
  by_cases hTd : c.time < Td
  · rw [runInOrHalt_step w M p oQ (oQ + (1 + lK)) Td c hR hTd] at hres
    unfold ramStepWithin at hres
    rw [show p[c.pc]? = some (.query regHp regQ regC regT) from hpc ▸ hIQ] at hres
    dsimp only at hres; split_ifs at hres with hpreT
    · obtain ⟨rest, hq⟩ := hin c hc
      rw [ramStep_query w M c regHp regQ regC regT p (hpc ▸ hIQ), ite_eq_left (hfit c hc), hq] at hres
      simp only [bind_assoc] at hres; obtain ⟨a, haQ, hk⟩ := (mem_supportWhere_bind P).1 hres
      have hPa : P ⟨g, x⟩ a := (mem_supportWhere_query_inr P ⟨g, x⟩ a).1 haQ
      split_ifs at hk with hok'
      · rw [pure_bind] at hk; dsimp only at hk
        set qc := queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a
        split_ifs at hk with hqcT
        · rw [pure_bind] at hk; simp only [runInOrHaltK] at hk; split_ifs at hk with htt
          · have hpc1 : qc.pc = oQ + 1 := by simp [qc, queryCfg, hpc]
            by_cases ha : A g x a
            · obtain ⟨htch1, htch2⟩ := hqTch c a hpc hc hPa ha
              have tQ := queryCfg_touchedBelow (spec := wireSpec I) (outLen := regT) (q := ⟨g, x⟩) (a := a) htch1 htch2
              obtain ⟨hPK, hBK⟩ := hpreK c a hpc hc hPa ha
              rw [runInOrHalt_sub (spec := wireSpec I) w M p (a := oQ + 1) (b := oQ + 1 + lK) Td ⟨by omega, by omega⟩ qc] at hk
              obtain ⟨r₁, hr₁, hcont⟩ := (mem_supportWhere_obind P).1 hk
              obtain ⟨hex₁, tK⟩ := hK a hPa ha Td qc r₁ hpc1 hPK hr₁
              cases r₁ with
              | inr oc =>
                simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff, Option.some.injEq] at hcont
                cases hcont; exact ⟨(fun _ h => by cases h), tQ.trans (tK.mono hBK)⟩
              | inl c₃ =>
                dsimp only at hcont tK
                have hpc₃ := hex₁ c₃ rfl
                rw [runInOrHalt_out w M p oQ (oQ + (1 + lK)) Td c₃ (by simp only [InR]; omega)] at hcont
                simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff, Option.some.injEq] at hcont
                cases hcont; exact ⟨(fun _ h => by cases h; omega), tQ.trans (tK.mono hBK)⟩
            · exfalso
              rw [runInOrHalt_sub (spec := wireSpec I) w M p (a := oQ + 1) (b := oQ + 1 + lG) Td ⟨by omega, by omega⟩ qc] at hk
              obtain ⟨r₁, hr₁, -⟩ := (mem_supportWhere_obind P).1 hk
              have hne : ∀ i : Fin numRegs, i ≠ regT → qc.data.regs i = c.data.regs i := fun _ hi => queryCfg_regs_ne hi
              exact (hG.2 x a hPa).2 ha Td qc hpc1
                ⟨queryCfg_regs_outLen, by rw [hne regC (by decide)]; exact wordsAt_writeWords _ _ _,
                  by rw [hne regC (by decide)]; exact hok'.2⟩
                (by rw [hne regQ (by decide)]; exact hqlen c hc) r₁ hr₁
          · simp at hk
        · simp [runInOrHaltK] at hk
      · rw [pure_bind] at hk; simp [runInOrHaltK] at hk
    · simp [runInOrHaltK] at hres
  · rw [runInOrHalt_deadline w M p oQ (oQ + (1 + lK)) Td c hR hTd] at hres; simp at hres

open Classical in
theorem codeQueryN_haltTouched_at_suf
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} (hw : 0 < w) (g : I.Tag)
    {serC guardC desC : Nat → List (RAMInstr numRegs)} {lS lG lD : Nat}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD) {tS L Lsuf : (I.dom g).denote → Nat} {tG tD : Nat → Nat}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    {p : RAMProgram numRegs} {offs : Slots} {dst room o hb : Nat} (hroom : 1 ≤ room)
    (hblk : BlockAt p o (codeQueryN serC guardC desC lS lG offs dst o))
    {Δ : List (Ty S)} (x : (I.dom g).denote) (ρ' : Env Δ) (Y : Nat)
    (hSer : SerFOKT (spec := wireSpec I) w M enc p (o + 4) lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOutX : ∀ n ws, OutS n ws x → ws.length = (packBits w (qEnc I g x)).length ∧
      n = (qEnc I g x).length ∧ ∃ rest, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
        ((ws.flatMap (wordBits w)).take n) = some (⟨g, x⟩, rest))
    (hG : AGuardTagHT P w M A g p (o + (4 + lS) + 1) lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : DesFOKNT (spec := wireSpec I) w M enc p (o + (4 + lS) + 1 + (lG + 4)) lD hb
      regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ y, A g x y → ∃ bs, In bs y ∧ bs.length ≤ Lsuf x ∧ aEnc I g x y = qEnc I g x ++ bs)
    (hL : ∀ y, A g x y → (aEnc I g x y).length ≤ L x) (hmD : Monotone tD)
    (hY : 2 * tS x + L x + tG (L x) + tD (Lsuf x) + 12 ≤ Y) :
    BlockHaltTouchedWhere (spec := wireSpec I) P w M p o (lS + lG + lD + 12)
      (fun c => FramePre w enc (.cons x ρ') offs hb dst room Y c ∧
        compFitsW w enc A (Comp.query g (.var .zero) : Comp O I (_ :: _) _) (.cons x ρ'))
      (fun c => c.data.regs regHp + Y) := by
  have hoG : o + 4 + lS + 1 = o + (4 + lS) + 1 := by omega
  simp only [codeQueryN] at hblk; rw [hoG] at hblk
  have hB1 : BlockAt p o (qSeg1 (offs.headD 0)) := hblk.left.left.left.left.left.left
  have hBQ : BlockAt p (o + (4 + lS)) [.query regHp regQ regC regT] :=
    blockAt_cast _ hblk.left.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega)
  have hB3 : BlockAt p (o + (4 + lS) + 1 + lG) qSeg3N :=
    blockAt_cast _ hblk.left.left.right (by simp [qSeg1, loadSlot, hlS, hlG]; omega)
  have hB4 : BlockAt p (o + (4 + lS) + 1 + (lG + 4 + lD)) (storeSlot regX regD dst) :=
    blockAt_cast _ hblk.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG, hlD]; omega)
  have key : ∀ a : (I.cod g).denote, ∃ bs : List Bool,
      A g x a → In bs a ∧ bs.length ≤ Lsuf x ∧ aEnc I g x a = qEnc I g x ++ bs := fun a =>
    if ha : A g x a then let ⟨bs, h⟩ := hsplitN a ha; ⟨bs, fun _ => h⟩
    else ⟨[], fun h => absurd h ha⟩
  choose bsf hbsf using key
  have hH1 := straight_spec (spec := wireSpec I) w M p (qSeg1 (offs.headD 0)) o hB1; rw [qSeg1_length] at hH1
  have hH1' := block_mono hH1 (Pre' := FramePre w enc (.cons x ρ') offs hb dst room Y)
    (Post' := fun c c' => c' = execs (qSeg1 (offs.headD 0)) c ∧ FramePre w enc (.cons x ρ') offs hb dst room Y c)
    (fun c _ hc => let ⟨_, hk⟩ := framePre_head hc; let ⟨_, _, _, hwin, hbhp, hfit, _⟩ := hc
      qSeg1_safe _ c (Phase.fits_mono (by omega) hfit)) (fun _ _ _ hc _ h => ⟨h, hc⟩) le_rfl
  obtain ⟨gS, hSB⟩ := hSer.1 x
  have hMidS : ∀ c, FramePre w enc (.cons x ρ') offs hb dst room Y c →
      Compile.Codec.SerFPre w enc hb regX regC (tS x) (I.dom g) x (execs (qSeg1 (offs.headD 0)) c) ∧
      (execs (qSeg1 (offs.headD 0)) c).data.regs regC = c.data.regs regHp := fun c hc => by
    obtain ⟨hR, -⟩ := framePre_head hc; obtain ⟨-, -, -, -, -, hfit, -⟩ := hc
    obtain ⟨hX, hC, hHp, -, hM⟩ := qSeg1_exec (offs.headD 0) c
    exact ⟨⟨by rw [hX, hHp, hM]; exact hR, by rw [hC, hHp], by rw [hC]; exact Phase.fits_mono (by omega) hfit⟩, hC.trans hHp⟩
  have hH_spec := det_seq hH1' hSB (fun c _ hc _ _ => (hMidS c hc).1)
  have hB1_tch := simple_blockExitsHaltTouchedWhere (spec := wireSpec I) (P := P) (w := w) (M := M) (p := p)
    (qSeg1 (offs.headD 0)) (Pre := FramePre w enc (.cons x ρ') offs hb dst room Y) (B := fun c => c.data.regs regHp + Y)
    hB1 rfl (fun c _ hc => by
      obtain ⟨-, hk⟩ := framePre_head hc; obtain ⟨-, -, _, hwin, hbhp, _, -⟩ := hc; dsimp only [List.headD] at hk ⊢
      simp [qSeg1, loadSlot, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, RAMBinOp.eval,
        Function.update, regD, regFp, regHp] at hk hwin hbhp ⊢; omega)
  have hH_tch := blockExitsHaltTouchedWhere_seq hH1' hB1_tch.toBlockHaltTouchedWhere
    (blockExitsHaltTouchedWhere_of_det (P := P) hSB (hSer.2 x) (fun _ _ h => h))
    (fun _ _ h => h) (fun _ _ _ => le_rfl)
    (fun c _ _ hc _ _ ⟨e1, _⟩ => by subst e1; let ⟨hP1, hC1⟩ := hMidS c hc; exact ⟨hP1, by rw [hC1]; omega⟩)
  let PreQ : RAMCfg numRegs → Prop := fun c =>
    (∃ mem0 ws, OutS (c.data.regs regQ) ws x ∧ c.data.mem = writeWords mem0 (c.data.regs regHp) ws) ∧
    c.data.regs regQ = (qEnc I g x).length ∧ c.data.regs regC = c.data.regs regHp + (packBits w (qEnc I g x)).length ∧
    (packBits w (qEnc I g x)).length ≤ tS x ∧ 0 < hb ∧ hb ≤ c.data.regs regHp ∧
    c.data.regs regFp + dst < hb ∧ Fits w (c.data.regs regHp + Y)
  have hne : ∀ (c : RAMCfg numRegs) (a : (I.cod g).denote) (i : Fin numRegs), i ≠ regT →
      (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs i = c.data.regs i :=
    fun _ _ _ hi => queryCfg_regs_ne hi
  have hQH := queryAfterHead_exitsHT (PreQ := PreQ) (B := fun c => c.data.regs regHp + Y) x (by omega)
    (by simpa using hBQ 0 (by simp))
    (fun c ⟨_, hQ, _, hle, _, _, _, hF⟩ => by rw [hQ, ← DslWordCodecProofs.packBits_length hw]; exact Phase.fits_mono (by omega) hF)
    (fun c ⟨⟨_, ws, hO, hm⟩, hQ, _⟩ => let ⟨hwsl, _, rest, hdec⟩ := hOutX _ _ hO
      ⟨rest, by unfold queryIn; rw [hm, unpackWords_writeWords_take _ _ _ (by rw [hQ, ← DslWordCodecProofs.packBits_length hw, hwsl])]; exact hdec⟩)
    (fun _ hc => hc.2.1) hG
    (fun a hPa ha => queryTailN_exitsHT hw g x a hPa ha hG hB3 hKD hD hB4 (bsf a) (hbsf a ha).1 (hbsf a ha).2.2)
    (fun c a _ ⟨_, hQ, hC, hle, _⟩ _ ha => by
      have := hL a ha; have := DslWordCodecProofs.packBits_length_le hw (aEnc I g x a)
      rw [hQ, ← DslWordCodecProofs.packBits_length hw, hC]; exact ⟨by omega, by omega⟩)
    (fun c a _ ⟨_, hQ, hC, hle, h0, hbhp, hfd, hF⟩ _ ha => by
      have := hL a ha; have := DslWordCodecProofs.packBits_length_le hw (aEnc I g x a); have := hmD (hbsf a ha).2.1
      exact ⟨⟨⟨queryCfg_regs_outLen, by rw [hne c a regC (by decide)]; exact wordsAt_writeWords _ _ _,
        by rw [hne c a regC (by decide)]; exact Phase.fits_mono (by omega) hF⟩,
        by rw [hne c a regQ (by decide)]; exact hQ, by rw [hne c a regC (by decide), hne c a regHp (by decide)]; exact hC,
        h0, by rw [hne c a regHp (by decide)]; exact hbhp, by rw [hne c a regFp (by decide)]; exact hfd,
        by rw [hne c a regC (by decide)]; exact Phase.fits_mono (by omega) hF⟩, by rw [hne c a regC (by decide)]; omega⟩)
  have hAll := blockExitsHaltTouchedWhere_seq (PreA := fun c => FramePre w enc (.cons x ρ') offs hb dst room Y c ∧
      compFitsW w enc A (Comp.query g (.var .zero) : Comp O I (_ :: _) _) (.cons x ρ'))
    hH_spec (hH_tch.toBlockHaltTouchedWhere.mono (fun _ _ hc => hc.1) (fun _ _ _ => le_rfl)) hQH
    (fun _ _ hc => hc.1) (fun _ _ _ => le_rfl)
    (fun c _ _ ⟨hFP, _⟩ _ _ ⟨⟨_, _⟩, e2, ws, hO, hwsl, hm, hcur, hhp, _, hKp⟩ => by
      subst e2; obtain ⟨-, -, h0, hwin, hbhp, hfit, -⟩ := hFP; obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1_exec (offs.headD 0) c
      obtain ⟨hwslen, hn, -⟩ := hOutX _ _ hO
      have hfp : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regFp = c.data.regs regFp := by rw [hKp _ hKS2, hFp1]
      have hhp' : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regHp = c.data.regs regHp := by rw [hhp, hHp1]
      exact ⟨⟨⟨c.data.mem, ws, hO, by rw [hm, hC1, hM1, hhp']⟩, hn, by rw [hcur, hC1, hhp', hwslen],
        by rw [← hwslen]; exact hwsl, h0, by rw [hhp']; exact hbhp, by rw [hfp]; omega, by rw [hhp']; exact hfit⟩, by rw [hhp']⟩)
  rw [show lS + lG + lD + 12 = (4 + lS) + (1 + (lG + 4 + lD + 3)) by omega]; exact hAll.toBlockHaltTouchedWhere

theorem codeQueryN_haltTouched_at
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} (hw : 0 < w) (g : I.Tag)
    {serC guardC desC : Nat → List (RAMInstr numRegs)} {lS lG lD : Nat}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD) {tS L : (I.dom g).denote → Nat} {tG tD : Nat → Nat}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    {p : RAMProgram numRegs} {offs : Slots} {dst room o hb : Nat} (hroom : 1 ≤ room)
    (hblk : BlockAt p o (codeQueryN serC guardC desC lS lG offs dst o))
    {Δ : List (Ty S)} (x : (I.dom g).denote) (ρ' : Env Δ) (Y : Nat)
    (hSer : SerFOKT (spec := wireSpec I) w M enc p (o + 4) lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOutX : ∀ n ws, OutS n ws x → ws.length = (packBits w (qEnc I g x)).length ∧
      n = (qEnc I g x).length ∧ ∃ rest, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
        ((ws.flatMap (wordBits w)).take n) = some (⟨g, x⟩, rest))
    (hG : AGuardTagHT P w M A g p (o + (4 + lS) + 1) lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : DesFOKNT (spec := wireSpec I) w M enc p (o + (4 + lS) + 1 + (lG + 4)) lD hb
      regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ y, A g x y → ∃ bs, In bs y ∧ aEnc I g x y = qEnc I g x ++ bs)
    (hL : ∀ y, A g x y → (aEnc I g x y).length ≤ L x) (hmD : Monotone tD)
    (hY : 2 * tS x + L x + tG (L x) + tD (L x) + 12 ≤ Y) :
    BlockHaltTouchedWhere (spec := wireSpec I) P w M p o (lS + lG + lD + 12)
      (fun c => FramePre w enc (.cons x ρ') offs hb dst room Y c ∧
        compFitsW w enc A (Comp.query g (.var .zero) : Comp O I (_ :: _) _) (.cons x ρ'))
      (fun c => c.data.regs regHp + Y) :=
  codeQueryN_haltTouched_at_suf P hw g hlS hlG hlD (Lsuf := L) hKS2 hKD hroom hblk x ρ' Y hSer hOutX hG hD
    (fun y hy => let ⟨bs, hin, heq⟩ := hsplitN y hy
      ⟨bs, hin, by have hlen := congrArg List.length heq; have := hL y hy; simp only [List.length_append] at hlen; omega, heq⟩)
    hL hmD hY

end TailAndHead

end CoreCompilers

/-! ## 4. Native query serializers & bridges (`PqQuerySer`, `PqAnsBridge`, `SessQuerySer`, `SessLayPt`) -/

section NativeQueries

theorem pqFlatSer_t {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : DslBitCodecProofs.tyFlat t) (π : List Bool),
      NSerIT (Native.PqQuerySer.flatSer (w := w) h13 t h π)
  | .base b, _, π => nserBase_t h13 b π
  | .unit, _, π => nserUnit_t π
  | .bool, _, π => nserBool_t h13 π
  | .nat, _, π => nserNat_t h13 π
  | .opt t, h, π => nserOpt_t h13 (pqFlatSer_t h13 t h (π ++ [false]))
  | .prod t u, h, π => nserProd_t h13 (pqFlatSer_t h13 t h.1 (π ++ [false])) (pqFlatSer_t h13 u h.2 (π ++ [true]))
  | .sum t u, h, π => nserSum_t h13 (pqFlatSer_t h13 t h.1 (π ++ [true])) (pqFlatSer_t h13 u h.2 (π ++ [true]))
  | .list _, h, _ | .tbl _, h, _ => h.elim

theorem authPTagDomSer_t {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ t : AuthPTag, NSerIT (Native.PqQuerySer.authPTagDomSer (w := w) h13 t)
  | .inl _ | .inr _ => nserPrefixed_t h13 _ (pqFlatSer_t h13 _ _ [])

@[expose] def PqIfaceQuerySerT {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {w : Nat} (S : PqIfaceQuerySer B w) : Prop :=
  ∀ g : I.Tag, NSerIT (S.ser g)

theorem pqAuthPrimQuerySer_t {w : Nat} (hw : 0 < w) :
    PqIfaceQuerySerT (Native.PqQuerySer.pqAuthPrimQuerySer hw) := fun t => authPTagDomSer_t regQ_ge_13 t

theorem pqAuthSigDdhQuerySer_t {w : Nat} (hw : 0 < w) :
    PqIfaceQuerySerT (Native.PqQuerySer.pqAuthSigDdhQuerySer hw)
  | .inl t => nserPrefixed_t regQ_ge_13 [false] (authPTagDomSer_t regQ_ge_13 t)
  | .inr (.inl m) => nserPrefixed_t regQ_ge_13 [true, false] (nserBase_t (S := pqAtomicSig) (w := w) regQ_ge_13 (AtomicSort.pbytes m) [])
  | .inr (.inr ()) => nserPrefixed_t regQ_ge_13 [true, true] (pqFlatSer_t regQ_ge_13 (sigAndDdhOracle.dom (.inr ())) ⟨trivial, trivial, trivial⟩ [])

theorem pqPrfMkQuerySer_t {w : Nat} (hw6 : 6 ≤ w) :
    PqIfaceQuerySerT (Native.PqQuerySer.pqPrfMkQuerySer hw6)
  | .inl t => nserPrefixed_t regQ_ge_13 [false] (authPTagDomSer_t regQ_ge_13 t)
  | .inr s => nserPrefixed_t regQ_ge_13 [true] (fun M p o hb H R salt? acc hc =>
      Native.PqQuerySer.effSalt32Ser_blockTouched regQ_ge_13 hw6 s M p o hb H R salt? acc hc)

theorem pqPrfHmacQuerySer_t {w : Nat} (hw : 0 < w) :
    PqIfaceQuerySerT (Native.PqQuerySer.pqPrfHmacQuerySer hw)
  | .inl t => nserPrefixed_t regQ_ge_13 [false] (authPTagDomSer_t regQ_ge_13 t)
  | .inr m => nserPrefixed_t regQ_ge_13 [true] (nserBase_t (S := pqAtomicSig) (w := w) regQ_ge_13 (AtomicSort.pbytes m) [])

theorem pqBridge_desFOKNT_of_fits {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (B : PqIfaceAnsBridge I W) {w : Nat} (hw : 0 < w) (g : I.Tag)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (hc : BlockAt p o (B.desCode w hw g o)) :
    DesFOKNT (spec := spec) w M MacroWord.Ser.sEnc p o (B.desLen w hw g) hb regC regQ regT regX
      (· = regFp) (I.cod g) (ndesSlopeTD (B.codLay g) w)
      (fun bs v => bs = layEnc MacroWord.Ser.sEnc (B.codLay g) v ∧ Fits w bs.length) :=
  ndes_desFOKNT (B.codLay g) (B.layW w g) hw M p o hb regC regQ regT regX (· = regFp) _ _
    nwRegs_regC_regQ regX_ne_regHp keep_regFp (fun _ v ⟨hbs, hf⟩ => by
      have hvf := Native.PqAnsBridge.valFitsW_of_layNoNat (B.codLay g) (B.noNat g) v (hbs ▸ hf)
      subst hbs
      have hcst := ndes_slope_cost (enc := MacroWord.Ser.sEnc) hw (B.codLay g) (B.layW w g)
        (noListLay_of_layNoNat (B.codLay g) (B.noNat g)) v
      exact ⟨rfl, B.layOK_all g v, hvf, by unfold ndesSlopeTD; nlinarith [hcst]⟩) hc

theorem pqQuerySer_serFOKT {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {w : Nat} (S : PqIfaceQuerySer B w) (hS : PqIfaceQuerySerT S)
    (hw : 0 < w) (g : I.Tag) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (hc : BlockAt p o (S.serCode g o)) :
    SerFOKT (spec := spec) w M MacroWord.Ser.sEnc p o (S.serLen g) hb regX regC regQ (SerKeepN regQ)
      (I.dom g) (S.serTime g)
      (fun n ws x => ws = packBits w (BitCodec.encode (B.toQ g x)) ∧
        n = (BitCodec.encode (B.toQ g x)).length) :=
  nwSer_serFOKT_of hw regQ_ge_13 (S.ser g) (hS g) M p o hb regX (fun _ h => h)
    (fun x => by have := S.time_bits_le g x; unfold PqIfaceQuerySer.serTime; omega)
    (fun x => by rw [S.bits_eq g x]; exact ⟨rfl, rfl⟩) hc

theorem pqBridge_lenGuard_aGuardTagHT {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (B : PqIfaceAnsBridge I W) (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w cap : Nat} {M : RAMMacros} {g : I.Tag}
    [BitCodec (Σ g' : I.Tag, (I.dom g').denote)]
    [BitCodec (Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)]
    (hsplit : ∀ g' x y, aEnc I g' x y = qEnc I g' x ++ layEnc MacroWord.Ser.sEnc (B.codLay g') y)
    (hcap : Fits w cap) {p : RAMProgram numRegs} {o : Nat} (hblk : BlockAt p o (pqLenGuardBlk cap o))
    (hPA : ∀ x y, P ⟨g, x⟩ y → B.nativeAnsA cap g x y) :
    AGuardTagHT P w M (B.nativeAnsA cap) g p o 5 regQ regC regT (fun _ => 4) :=
  aGuardTagHT_of_controlOrHalt P (pqLenGuardBlk cap o)
    (AGuardOK.atTag (B.lenGuard_aGuardOK hsplit hcap hblk) g) hblk rfl hPA

theorem sessFlatSer_t {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : Native.SessQuerySer.tyFlat t = true) (π : List Bool),
      NSerIT (Native.SessQuerySer.flatSer (w := w) h13 t h π)
  | .base b, _, π => nserBase_t h13 b π
  | .unit, _, π => nserUnit_t π
  | .bool, _, π => nserBool_t h13 π
  | .nat, _, π => nserNat_t h13 π
  | .opt t, h, π => nserOpt_t h13 (sessFlatSer_t h13 t h (π ++ [false]))
  | .prod t u, h, π => nserProd_t h13 (sessFlatSer_t h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [false]))
      (sessFlatSer_t h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]))
  | .sum t u, h, π => nserSum_t h13 (sessFlatSer_t h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [true]))
      (sessFlatSer_t h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]))
  | .list _, h, _ | .tbl _, h, _ => Bool.noConfusion h

theorem prefixedFlatSer_t {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (t : Ty S) (h : Native.SessQuerySer.tyFlat t = true) :
    NSerIT (Native.SessQuerySer.prefixedFlatSer (w := w) h13 pre t h) :=
  nserPrefixed_t h13 pre (sessFlatSer_t h13 t h [])

section SessSerializers

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

theorem sessDomSer_t (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (o : SessOp) (ho : Native.SessQuerySer.sessOpFlat o = true) :
    NSerIT (Native.SessQuerySer.sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o ho) := prefixedFlatSer_t h13 _ _ _
theorem symOpDomSer_t (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (o : AtomicSymOp) : NSerIT (Native.SessQuerySer.symOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o) :=
  sessDomSer_t w h13 pre (.sym o) rfl
theorem grpOpDomSer_t (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (o : AtomicGroupOp) : NSerIT (Native.SessQuerySer.grpOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o) :=
  sessDomSer_t w h13 pre (.grp o) rfl
theorem spqrFlatOpDomSer_t (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (o : AtomicSpqrKemOp) (ho : Native.SessQuerySer.spqrOpFlat o = true) :
    NSerIT (Native.SessQuerySer.spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o ho) :=
  sessDomSer_t w h13 pre (.spqr o) ho
theorem ptEncDomSer_t (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) :
    NSerIT (Native.SessQuerySer.ptEncDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre) := sessDomSer_t w h13 pre .ptEnc rfl
theorem ptDecDomSer_t (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) :
    NSerIT (Native.SessQuerySer.ptDecDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre) := sessDomSer_t w h13 pre .ptDec rfl
theorem curveOpDomSer_t (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (o : AtomicCurveCheckOp) : NSerIT (Native.SessQuerySer.curveOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o) :=
  sessDomSer_t w h13 pre (.curve o) rfl
theorem samplePtDomSer_t (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) :
    NSerIT (Native.SessQuerySer.samplePtDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre) := sessDomSer_t w h13 pre .samplePt rfl
theorem ckaChalSer_t [SampleableType Pt] (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (g : CKATag) : NSerIT (Native.SessQuerySer.ckaChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g) :=
  prefixedFlatSer_t h13 _ _ _
theorem prngChalSer_t [SampleableType Pt] (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (g : PRNGTag) : NSerIT (Native.SessQuerySer.prngChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g) :=
  prefixedFlatSer_t h13 _ _ _
theorem fsaeadHeaderChalSer_t [SampleableType Pt] (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (g : FSAEADTag) : NSerIT (Native.SessQuerySer.fsaeadHeaderChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g) :=
  prefixedFlatSer_t h13 _ _ _
theorem fig8SmChalSer_t [SampleableType Pt] (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (g : SMTag) : NSerIT (Native.SessQuerySer.fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g) :=
  prefixedFlatSer_t h13 _ _ _
theorem fig8SmDFChalSer_t [SampleableType Pt] (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (g : SMTagDF) : NSerIT (Native.SessQuerySer.fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g) :=
  prefixedFlatSer_t h13 _ _ _
theorem extractPtPrfChalSer_t (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) :
    NSerIT (Native.SessQuerySer.extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre) := prefixedFlatSer_t h13 _ _ _
theorem saltPrfChalSer_t (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) :
    NSerIT (Native.SessQuerySer.saltPrfChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre) := prefixedFlatSer_t h13 _ _ _
theorem slotOtccaChalSer_t (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (g : OTCCATag) : NSerIT (Native.SessQuerySer.slotOtccaChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g) :=
  prefixedFlatSer_t h13 _ _ _
theorem fsaeadPubChalSer_t (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (g : FSAEADTag) : NSerIT (Native.SessQuerySer.fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g) :=
  prefixedFlatSer_t h13 _ _ _

theorem sLayPt_desFOKNT_of_fits [Zero Pt] {w : Nat} (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = Native.SessLayPt.ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
    (hno : Native.SessQuerySer.layNoNatTag (Native.SessLayPt.sLayPt ℓ Pt t (adm_noTbl t ha)) = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (hc : BlockAt p o (Native.SessLayPt.sLayPtDesCode w hw t (adm_noTbl t ha) o)) :
    DesFOKNT (spec := spec) w M (Native.PqLay.aEnc ℓ Pt) p o
      (Native.SessLayPt.sLayPtDesLen w hw t (adm_noTbl t ha)) hb
      regC regQ regT regX (· = regFp) t (ndesTD (Native.SessLayPt.sLayPt ℓ Pt t (adm_noTbl t ha)) w)
      (fun bs v => bs = layEnc (Native.PqLay.aEnc ℓ Pt) (Native.SessLayPt.sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
        Fits w bs.length) :=
  ndes_desFOKNT' (Native.SessLayPt.sLayPt ℓ Pt t (adm_noTbl t ha))
    (Native.SessLayPt.sLayPt_layW w t (adm_noTbl t ha)) hw M p o hb regC regQ regT regX (· = regFp) _
    nwRegs_regC_regQ regX_ne_regHp keep_regFp (fun _ v ⟨hbs, hf⟩ =>
      ⟨hbs, Native.SessLayPt.sLayPt_layOK hPt t (adm_noTbl t ha) ha v,
       Native.SessQuerySer.valFitsW_of_layNoNatTag (Native.SessLayPt.sLayPt ℓ Pt t (adm_noTbl t ha)) hno v (hbs ▸ hf)⟩) hc

end SessSerializers

end NativeQueries

end Computational.Proofs.WordRAM.Compile.Touched.Queries
