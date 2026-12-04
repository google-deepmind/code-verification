/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.Basic  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWordListCodec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileCodec2PW  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore

/-!
# Touched-address sidecar for MacroWord codecs, phase/query wrappers, and `shift1Code`

Untrusted, strictly additive sidecar (`Compile/Touched/MacroWord.lean`). Proves `BlockTouched` /
`DetBT` bounds for the MacroWord (de)serializer stack and shared codec/phase contracts:

* §1 **`DetBT` combinators**: `DetBT`, `of_detB_blockTouched`, `toBlockTouched`, `detBT_straight`,
  `detBT_seq`, `detBT_ite_true`, `detBT_ite_false`, `detBT_loop`, `detBT_loopK`, `detBT_param`,
  and `detBT_point`.
* §2 **Navigation & word-copy (`MacroWord.Nav`)**: `navCode_isSimpleAll`,
  `navCode_instrsTouchedBelow`, `dstCode_instrsTouchedBelow`, and `BlockPostTouched` word-copy.
* §3 **Serializers & deserializers**: `SerIT`, `serFlat_BT`, `DesIPT`, `DesIT`, `desValFlat_BT`.
* §4 **Shared codec/phase contracts & wrappers**: `SerFOKT`, `DesFOKT`, `DesOKT`, `SerOKPT`,
  `SerOKT`, `SerIT.toSerFOKT_tag`, `DesIPT.toDesFOKT`, `DesIPT.toDesOKT`, `SerIT.toSerOKPT`,
  `serHalt_blockTouched`, and `serShift1Halt_blockTouched`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.MacroWord

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond
  Fits wordsFor packBits wordBits writeWords)
open _root_.ReductionDsl (Sig Ty SigCodec)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat tyNodes)
open Computational.Proofs.WordRAM.RamLib.Run (InR runIn_out)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_data condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr ValFitsW)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_of det_seq det_straight det_vac
  det_ite_true det_ite_false det_loop)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT det_loopK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rSB rD
  navFrom NavIn navStep navSteps navCode navCode_data copyBody copyLoop fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc basePre basePre_regs iteC iteC_parts
  serCode serSz serCode_length serLen SerPre det_param nav_pre push_data load_data serPre_frameT
  serPre_goto serPre_fst)
open Computational.Proofs.WordRAM.Compile.MacroWord.Des (dstCode dst dstCode_data desCode desAlloc
  DesPre DesPost baseA baseA_data nat_ws)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComp (desSz desCode_length optP optP_data
  link_data sumP sumP_data sumP_tag prodP prodP_data child_pre post_one)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (SerIPre DesIPre SerI DesI serFlat)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (det_point)
open Computational.Proofs.WordRAM.Compile.Codec (SerFPre SerFOK DesFPre DesFOK)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT regOut regLen regSt SerHaltPre
  serPreCode serPostCode serPreCode_exec)
open Computational.Proofs.WordRAM.Compile.CompileSim (SerOKP serOKP_of_serOK)
open Computational.Proofs.WordRAM.Compile.QueryCodec (ValFlat valFlat_of_tyFlat DesIP DesI.toDesIP
  desValFlat serWrapTagPro serWrapEpi serWrapTagCode serWrapTagTime SerWrapTagOut SerKeep DesKeep
  serWrapTagPro_exec desWrapPro desWrapEpi desWrapCode desWrapPro_exec desValFlatTD DesValFlatIn
  des_det_valFlat)
open Computational.Proofs.WordRAM.Compile.MacroWordCodecIface (desPhasePro desPhaseWrap
  desPhasePro_exec serPhasePro serPhaseWrap serPhasePro_exec OutWord serPre_snd_vf ser_det_vf)
open Computational.Proofs.WordRAM.Compile.CompileCodec (blockAt_cons_right)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (sR2 sR7 shift1Prologue shift1Body
  shift1Loop shift1Code shift1Prologue_exec Shift1PreV Shift1PostV shift1Code_spec)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow isSimple isSimpleAll
  InstrTouchedBelow InstrsTouchedBelow instrsTouchedBelow_append execs_touchedBelow
  BlockTouched BlockExitsTouched blockTouched_of_det blockExitsTouched_of_det touchedBelow_of_det
  simple_blockTouched)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore (BlockPostTouched
  simple_blockPostTouched noMem_blockTouched blockAt_while_parts runIn_branch_inv allNoMem isNoMem)

/-! ## 1. `DetBT` combinators -/

section DetBT

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {r w : Nat} {M : RAMMacros} {p : RAMProgram r}

/-- Deterministic straight-line block carrying both postcondition `Q` and exit touched bound `B`. -/
abbrev DetBT (w : Nat) (M : RAMMacros) (p : RAMProgram r) (o len : Nat) (Pre : RAMCfg r → Prop)
    (g : RAMCfg r → RAMCfg r) (Q : RAMCfg r → RAMCfg r → Prop) (t : Nat)
    (B : RAMCfg r → Nat) : Prop :=
  DetB (spec := spec) w M p o len Pre g (fun c c' => Q c c' ∧ TouchedBelow (B c) c c') t

theorem DetBT.toDetB {o len t : Nat} {Pre : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : DetBT (spec := spec) w M p o len Pre g Q t B) :
    DetB (spec := spec) w M p o len Pre g Q t :=
  h.mono' (fun _ hc => hc) (fun _ _ _ hq => hq.1) le_rfl

theorem DetBT.touched {o len t : Nat} {Pre : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : DetBT (spec := spec) w M p o len Pre g Q t B)
    {c : RAMCfg r} (hpc : c.pc = o) (hc : Pre c) :
    TouchedBelow (B c) c (g c) :=
  (h.facts hpc hc).2.1.2

theorem DetBT.toBlockExitsTouched {o len t : Nat} {Pre : RAMCfg r → Prop}
    {g : RAMCfg r → RAMCfg r} {Q : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : DetBT (spec := spec) w M p o len Pre g Q t B) :
    BlockExitsTouched (spec := spec) w M p o len Pre B :=
  blockExitsTouched_of_det h (fun _ hpc hc => h.touched hpc hc)

theorem DetBT.toBlockTouched {o len t : Nat} {Pre : RAMCfg r → Prop}
    {g : RAMCfg r → RAMCfg r} {Q : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : DetBT (spec := spec) w M p o len Pre g Q t B) :
    BlockTouched (spec := spec) w M p o len Pre B :=
  blockTouched_of_det h (fun _ hpc hc => h.touched hpc hc)

/-- Combine any black-box `DetB` with a model-free `BlockTouched` proof into a `DetBT`. -/
theorem DetBT.of_detB_blockTouched {o len t : Nat} {Pre : RAMCfg r → Prop}
    {g : RAMCfg r → RAMCfg r} {Q : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hD : DetB (spec := spec) w M p o len Pre g Q t)
    (hT : BlockTouched (spec := spec) w M p o len Pre B) :
    DetBT (spec := spec) w M p o len Pre g Q t B :=
  hD.mono' (fun _ hc => hc)
    (fun _ hpc hc hq => ⟨hq, touchedBelow_of_det hD hT hpc hc⟩) le_rfl

theorem DetBT.mono {o len t t' : Nat} {Pre Pre' : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q Q' : RAMCfg r → RAMCfg r → Prop} {B B' : RAMCfg r → Nat}
    (h : DetBT (spec := spec) w M p o len Pre g Q t B)
    (hPre : ∀ c, Pre' c → Pre c)
    (hQ : ∀ c, c.pc = o → Pre' c → Q c (g c) → Q' c (g c))
    (hB : ∀ c, c.pc = o → Pre' c → B c ≤ B' c)
    (ht : t ≤ t') :
    DetBT (spec := spec) w M p o len Pre' g Q' t' B' :=
  h.mono' hPre
    (fun c hpc hc ⟨hq, htb⟩ => ⟨hQ c hpc hc hq, htb.mono (hB c hpc hc)⟩) ht

theorem DetBT.len_eq {o len len' t : Nat} {Pre : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : DetBT (spec := spec) w M p o len Pre g Q t B) (e : len = len') :
    DetBT (spec := spec) w M p o len' Pre g Q t B :=
  e ▸ h

theorem detBT_vac (o len t : Nat) (g : RAMCfg r → RAMCfg r)
    (Q : RAMCfg r → RAMCfg r → Prop) (B : RAMCfg r → Nat) :
    DetBT (spec := spec) w M p o len (fun _ => False) g Q t B :=
  det_vac o len t g _

theorem detBT_straight (is : List (RAMInstr r)) (o : Nat) {Pre : RAMCfg r → Prop}
    {B : RAMCfg r → Nat} (hb : BlockAt p o is)
    (hsafe : ∀ c, Pre c → SafeAll w is c)
    (htch : ∀ c, Pre c → InstrsTouchedBelow (B c) is c) :
    DetBT (spec := spec) w M p o is.length Pre (execs is) (fun _ _ => True) is.length B :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) is o hb).mono'
    hsafe (fun c _ hc _ => ⟨trivial, execs_touchedBelow (htch c hc)⟩) le_rfl

theorem detBT_seq {o la lb tA tB : Nat} {PreA PreB : RAMCfg r → Prop}
    {gA gB : RAMCfg r → RAMCfg r} {QA QB : RAMCfg r → RAMCfg r → Prop}
    {BA BB B : RAMCfg r → Nat}
    (hA : DetBT (spec := spec) w M p o la PreA gA QA tA BA)
    (hB : DetBT (spec := spec) w M p (o + la) lb PreB gB QB tB BB)
    (hmid : ∀ c, c.pc = o → PreA c → QA c (gA c) → PreB (gA c))
    (hBA : ∀ c, c.pc = o → PreA c → BA c ≤ B c)
    (hBB : ∀ c, c.pc = o → PreA c → QA c (gA c) → BB (gA c) ≤ B c) :
    DetBT (spec := spec) w M p o (la + lb) PreA (fun c => gB (gA c))
      (fun c c'' => QA c (gA c) ∧ QB (gA c) c'') (tA + tB) B :=
  (det_seq hA hB (fun c hpc hc hq => hmid c hpc hc hq.1)).mono'
    (fun _ h => h)
    (fun c hpc hc ⟨⟨hqa, hta⟩, ⟨hqb, htb⟩⟩ =>
      ⟨⟨hqa, hqb⟩, (hta.mono (hBA c hpc hc)).trans (htb.mono (hBB c hpc hc hqa))⟩)
    le_rfl

theorem detBT_ite_true {o le lt tT : Nat} (cnd : RAMCond r) {Pre PreT : RAMCfg r → Prop}
    {gT : RAMCfg r → RAMCfg r} {QT : RAMCfg r → RAMCfg r → Prop}
    {BT B : RAMCfg r → Nat}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hT : DetBT (spec := spec) w M p (o + le + 2) lt PreT gT QT tT BT)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hPT : ∀ c, c.pc = o → Pre c → PreT (goto c (o + le + 2)))
    (hBT : ∀ c, c.pc = o → Pre c → BT (goto c (o + le + 2)) ≤ B c) :
    DetBT (spec := spec) w M p o (le + 2 + lt) Pre (fun c => gT (goto c (o + le + 2)))
      (fun c c' => QT (goto c (o + le + 2)) c') (tT + 2) B :=
  (det_ite_true cnd hbr hj hT hc hPT).mono'
    (fun _ h => h)
    (fun c hpc hp ⟨hqt, htt⟩ => ⟨hqt, (TouchedBelow.goto_left.1 htt).mono (hBT c hpc hp)⟩)
    le_rfl

theorem detBT_ite_false {o le lt tE : Nat} (cnd : RAMCond r) {Pre PreE : RAMCfg r → Prop}
    {gE : RAMCfg r → RAMCfg r} {QE : RAMCfg r → RAMCfg r → Prop}
    {BE B : RAMCfg r → Nat}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hE : DetBT (spec := spec) w M p (o + 1) le PreE gE QE tE BE)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hPE : ∀ c, c.pc = o → Pre c → PreE (goto c (o + 1)))
    (hBE : ∀ c, c.pc = o → Pre c → BE (goto c (o + 1)) ≤ B c) :
    DetBT (spec := spec) w M p o (le + 2 + lt) Pre
      (fun c => goto (gE (goto c (o + 1))) (o + (le + 2 + lt)))
      (fun c _ => QE (goto c (o + 1)) (gE (goto c (o + 1)))) (tE + 2) B :=
  (det_ite_false cnd hbr hj hE hc hPE).mono'
    (fun _ h => h)
    (fun c hpc hp ⟨hqe, hte⟩ =>
      ⟨hqe, TouchedBelow.goto_right.2 ((TouchedBelow.goto_left.1 hte).mono (hBE c hpc hp))⟩)
    le_rfl

theorem detBT_param {A : Type} {o len t : Nat} (Pre : RAMCfg r → Prop) (φ : RAMCfg r → A)
    (Pa : A → RAMCfg r → Prop) (Q : RAMCfg r → RAMCfg r → Prop) (B : RAMCfg r → Nat)
    (hPa : ∀ c, Pre c → Pa (φ c) c)
    (h : ∀ a, ∃ g, DetBT (spec := spec) w M p o len (Pa a) g
      (fun c c' => φ c = a → Q c c') t B) :
    ∃ g, DetBT (spec := spec) w M p o len Pre g Q t B := by
  refine det_param (spec := spec) Pre φ Pa
    (fun c c' => Q c c' ∧ TouchedBelow (B c) c c') hPa (fun a => ?_)
  obtain ⟨g, hg⟩ := h a
  exact ⟨g, hg.mono' (fun _ hc => hc)
    (fun _ _ _ ⟨hq, htb⟩ he => ⟨hq he, htb⟩) le_rfl⟩

theorem detBT_point {o len t : Nat} (Pre : RAMCfg r → Prop)
    (Q : RAMCfg r → RAMCfg r → Prop) (B : RAMCfg r → Nat)
    (h : ∀ c0, c0.pc = o → Pre c0 →
      ∃ g, DetBT (spec := spec) w M p o len (fun c => c = c0) g
        (fun c c' => c = c0 → Q c c') t (fun _ => B c0)) :
    ∃ g, DetBT (spec := spec) w M p o len Pre g Q t B := by
  refine det_point (spec := spec) Pre (fun c c' => Q c c' ∧ TouchedBelow (B c) c c')
    (fun c0 hpc hc0 => ?_)
  obtain ⟨g, hg⟩ := h c0 hpc hc0
  exact ⟨g, hg.mono' (fun _ hc => hc)
    (fun c _ _ ⟨hq, htb⟩ e => by subst e; exact ⟨hq rfl, htb⟩) le_rfl⟩

/-- Counted loop with constant ceiling `B₀`. -/
theorem detBT_loop {o lb tB : Nat} (cnd : RAMCond r) (Inv : Nat → RAMCfg r → Prop)
    (B₀ : Nat) {gB : RAMCfg r → RAMCfg r}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hB : ∀ k, DetBT (spec := spec) w M p (o + 1) lb (Inv (k + 1)) gB
      (fun _ c' => Inv k c') tB (fun _ => B₀))
    (K : Nat) :
    ∃ g, DetBT (spec := spec) w M p o (lb + 2) (Inv K) g
      (fun _ c' => Inv 0 c') (K * (tB + 2) + 1) (fun _ => B₀) := by
  refine detBT_point (Inv K) (fun _ c' => Inv 0 c') (fun _ => B₀) (fun c0 _ hc0 => ?_)
  let InvT : Nat → RAMCfg r → Prop := fun k c => Inv k c ∧ TouchedBelow B₀ c0 c
  have hL := det_loop (spec := spec) (w := w) (M := M) (p := p) cnd InvT (gB := gB) hbr hj
    (fun k c pc' h => ⟨hInv k c pc' h.1, TouchedBelow.goto_right.2 h.2⟩)
    (fun c hpc h => hcnd0 c hpc h.1)
    (fun k c hpc h => hcndS k c hpc h.1)
    (fun k => (hB k).mono' (fun _ h => h.1)
      (fun _ _ h ⟨hi, htb⟩ => ⟨hi, h.2.trans htb⟩) le_rfl) K
  exact ⟨_, hL.mono' (fun c e => by subst e; exact ⟨hc0, TouchedBelow.refl B₀ c⟩)
    (fun c _ e ⟨hi0, htb⟩ => by subst e; exact ⟨fun _ => hi0, htb⟩) le_rfl⟩

/-- Iteration-dependent counted loop (`LoopV.det_loopK`) with constant ceiling `B₀`. -/
theorem detBT_loopK {o lb : Nat} (tB : Nat → Nat) (cnd : RAMCond r)
    (Inv : Nat → RAMCfg r → Prop) (κ : RAMCfg r → Nat) (B₀ : Nat)
    (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hκ : ∀ k c, Inv (k + 1) c → κ c = k + 1)
    (hB : ∀ k, ∃ g, DetBT (spec := spec) w M p (o + 1) lb (Inv (k + 1)) g
      (fun _ c' => Inv k c') (tB k) (fun _ => B₀))
    (K : Nat) :
    ∃ g, DetBT (spec := spec) w M p o (lb + 2) (Inv K) g
      (fun _ c' => Inv 0 c') (loopT tB K) (fun _ => B₀) := by
  refine detBT_point (Inv K) (fun _ c' => Inv 0 c') (fun _ => B₀) (fun c0 _ hc0 => ?_)
  let InvT : Nat → RAMCfg r → Prop := fun k c => Inv k c ∧ TouchedBelow B₀ c0 c
  obtain ⟨gL, hL⟩ := det_loopK (spec := spec) (w := w) (M := M) (p := p) tB cnd InvT κ hbr hj
    (fun k c pc' h => ⟨hInv k c pc' h.1, TouchedBelow.goto_right.2 h.2⟩)
    (fun c hpc h => hcnd0 c hpc h.1)
    (fun k c hpc h => hcndS k c hpc h.1)
    (fun k c h => hκ k c h.1)
    (fun k => by
      obtain ⟨gk, hgk⟩ := hB k
      exact ⟨gk, hgk.mono' (fun _ h => h.1)
        (fun _ _ h ⟨hi, htb⟩ => ⟨hi, h.2.trans htb⟩) le_rfl⟩) K
  exact ⟨gL, hL.mono' (fun c e => by subst e; exact ⟨hc0, TouchedBelow.refl B₀ c⟩)
    (fun c _ e ⟨hi0, htb⟩ => by subst e; exact ⟨fun _ => hi0, htb⟩) le_rfl⟩

end DetBT

/-! ## 2. Navigation, destination prefix, and `BlockPostTouched` word-copy -/

section Nav

theorem navStep_isSimpleAll (b : Bool) : isSimpleAll (navStep b) = true := by
  cases b <;> rfl

theorem navSteps_isSimpleAll : ∀ π : List Bool, isSimpleAll (navSteps π) = true
  | [] => rfl
  | b :: π => by
      have hs : navSteps (b :: π) = navStep b ++ navSteps π := rfl
      rw [hs, Basic.isSimpleAll_append, navStep_isSimpleAll b, navSteps_isSimpleAll π]; rfl

@[simp] theorem navCode_isSimpleAll (π : List Bool) : isSimpleAll (navCode π) = true := by
  simp [navCode, navSteps_isSimpleAll, isSimple]

@[simp] theorem dstCode_isSimpleAll (ρ : List Bool) (b : Bool) :
    isSimpleAll (dstCode ρ b) = true := by
  cases b <;> simp [dstCode, isSimple]

theorem navSteps_instrsTouchedBelow (H : Nat) (π : List Bool) :
    ∀ (c : RAMCfg numRegs), c.data.regs rONE = 1 → NavIn c.data.mem H (c.data.regs rX) π →
      InstrsTouchedBelow H (navSteps π) c := by
  induction π with
  | nil => intro _ _ _; trivial
  | cons b π ih =>
      intro c h1 hn
      have hs : navSteps (b :: π) = navStep b ++ navSteps π := rfl
      rw [hs, instrsTouchedBelow_append]
      cases b with
      | false =>
          refine ⟨by simpa [navStep, InstrsTouchedBelow, InstrTouchedBelow] using hn.1,
            ih _ (by simp [navStep, exec, h1]) (by simpa [navStep, exec, NavIn] using hn.2)⟩
      | true =>
          refine ⟨by simp [navStep, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
                RAMBinOp.eval, h1]; simpa [NavIn] using hn.1,
            ih _ (by simp [navStep, exec, h1])
              (by simpa [navStep, exec, NavIn, h1, RAMBinOp.eval] using hn.2)⟩

theorem navCode_instrsTouchedBelow {H B : Nat} (π : List Bool) {c : RAMCfg numRegs}
    (h1 : c.data.regs rONE = 1) (hn : NavIn c.data.mem H (c.data.regs rR) π) (hHB : H ≤ B) :
    InstrsTouchedBelow B (navCode π) c := by
  refine InstrsTouchedBelow.mono (B := H) ?_ hHB
  exact ⟨trivial, navSteps_instrsTouchedBelow H π _ (by simp [exec, h1]) (by simpa [exec] using hn)⟩

theorem dstCode_instrsTouchedBelow {H B : Nat} (ρ : List Bool) (b : Bool) {c : RAMCfg numRegs}
    (h1 : c.data.regs rONE = 1) (hn : NavIn c.data.mem H (c.data.regs rR) ρ) (hHB : H ≤ B) :
    InstrsTouchedBelow B (dstCode ρ b) c := by
  rw [dstCode, instrsTouchedBelow_append]
  exact ⟨navCode_instrsTouchedBelow ρ h1 hn hHB, by cases b <;> simp [InstrsTouchedBelow, InstrTouchedBelow]⟩

private theorem copyLoop_bpt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs} (o B₀ : Nat)
    (hb : BlockAt p o (copyLoop o)) :
    BlockPostTouched (spec := spec) w M p o 7
      (fun c => c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧
        c.data.regs rX + c.data.regs rI ≤ c.data.regs rC ∧ c.data.regs rC + c.data.regs rI ≤ B₀)
      (fun _ _ => True) (fun _ => B₀) := by
  obtain ⟨hbr, hbody, hj⟩ := blockAt_while_parts hb
  let Inv : RAMCfg numRegs → Prop := fun c => c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧
    c.data.regs rX + c.data.regs rI ≤ c.data.regs rC ∧ c.data.regs rC + c.data.regs rI ≤ B₀
  have hB : BlockPostTouched (spec := spec) w M p (o + 1) copyBody.length
      (fun c => Inv c ∧ condHolds c (.eq rI rZ) = false) (fun _ c' => Inv c') (fun _ => B₀) :=
    simple_blockPostTouched copyBody hbody rfl (fun c _ ⟨⟨h1, hz, hXC, hCB⟩, hf⟩ _ => by
      have hIpos : 0 < c.data.regs rI := by
        simp only [condHolds, hz, decide_eq_false_iff_not] at hf; omega
      refine ⟨?_, ?_⟩
      · simp +decide [Inv, copyBody, exec, set_regs, RAMBinOp.eval, h1, hz]; omega
      · simp +decide [copyBody, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs]; omega)
  exact ((BlockPostTouched.loop (.eq rI rZ) Inv hbr hj (fun _ _ h => h) hB).mono
    (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ => le_rfl)).len_eq rfl

end Nav

/-! ## 3. Flat serializer (`SerIT`, `serFlat_BT`) -/

section Ser

variable {S : Sig} [SigCodec S] {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

private theorem bpt_after_nav {hb H R : Nat} {t : Ty S} {v : t.denote} {π : List Bool} {o L : Nat}
    (hnav : BlockAt p o (navCode π))
    (hrest : BlockPostTouched (spec := spec) w M p (o + (navCode π).length) L
      (fun c => SerPre w hb H R t v π c ∧ c.data.regs rX = navFrom c.data.mem R π)
      (fun _ _ => True) (fun c => c.data.regs rC + serLen w t v)) :
    BlockPostTouched (spec := spec) w M p o ((navCode π).length + L)
      (SerPre w hb H R t v π) (fun _ _ => True) (fun c => c.data.regs rC + serLen w t v) := by
  have hA := simple_blockPostTouched (spec := spec) (w := w) (M := M) (navCode π) hnav
    (navCode_isSimpleAll π)
    (Pre := SerPre w hb H R t v π) (Post := fun c c' => c' = execs (navCode π) c)
    (B := fun c => c.data.regs rC + serLen w t v)
    (fun c _ h _ => ⟨rfl, navCode_instrsTouchedBelow π h.2.1 (h.1 ▸ h.2.2.2.2.2.1) (by have := h.2.2.2.2.1; omega)⟩)
  exact hA.seq hrest (fun _ _ _ => le_rfl)
    (fun c c₁ _ h _ e => by
      subst e; have hd := navCode_data π c h.2.1
      exact ⟨nav_pre c h, by simp [hd, set_regs]⟩)
    (fun _ _ _ _ _ _ _ => trivial)

private theorem serArm_bpt {hb H R : Nat} (o : Nat) (k : Fin numRegs)
    (t' : Ty S) (v' : t'.denote) (π : List Bool) (t : Ty S) (v : t.denote) (b : Bool)
    (hcode : BlockAt p o ([.store rC k, .bin .add rC rC rONE] ++ serCode t (o + 2) (π ++ [b])))
    (hChild : BlockTouched (spec := spec) w M p (o + 2) (serCode t (o + 2) (π ++ [b])).length
      (SerPre w hb H R t v (π ++ [b])) (fun c => c.data.regs rC + serLen w t v))
    (hx : ∀ c, SerPre w hb H R t' v' π c →
      navFrom c.data.mem R π + (if b then 1 else 0) < H ∧
      Repr w sEnc hb H c.data.mem t v (c.data.mem (navFrom c.data.mem R π + if b then 1 else 0)))
    (hl : serLen w t' v' = 1 + serLen w t v) (hw : 0 < w) (hH : Fits w H) :
    BlockPostTouched (spec := spec) w M p o (2 + (serCode t (o + 2) (π ++ [b])).length)
      (SerPre w hb H R t' v' π) (fun _ _ => True) (fun c => c.data.regs rC + serLen w t' v') := by
  have hP := simple_blockPostTouched (spec := spec) (w := w) (M := M)
    [.store rC k, .bin .add rC rC rONE] hcode.left rfl
    (Pre := SerPre w hb H R t' v' π)
    (Post := fun c c' => c' = execs [.store rC k, .bin .add rC rC rONE] c)
    (B := fun c => c.data.regs rC + serLen w t' v')
    (fun _ _ _ _ => ⟨rfl, by simp [InstrsTouchedBelow, InstrTouchedBelow, hl]⟩)
  obtain ⟨_, hg⟩ := ser_det_vf (spec := spec) (M := M) (p := p) (hb := hb) (R := R) hw hH t (o + 2)
    (π ++ [b]) v (by simpa using hcode.right)
  have hC := BlockPostTouched.of_detB hg hChild
  exact hP.seq hC (fun _ _ _ => le_rfl) (fun c c₁ _ h _ e => by
    subst e
    obtain ⟨hR, h1, hz, hwr, hC', hn, hr, hf⟩ := h
    obtain ⟨hxH, hrx⟩ := hx c ⟨hR, h1, hz, hwr, hC', hn, hr, hf⟩
    obtain ⟨pm, pc, pr⟩ := push_data k c h1
    have hagree : ∀ a, a < H → (execs [.store rC k, .bin .add rC rC rONE] c).data.mem a = c.data.mem a :=
      fun a ha => by rw [pm, Function.update_of_ne (by omega)]
    obtain ⟨e1, e2⟩ := MacroWord.Nav.nav_stable hagree R π hn
    refine ⟨⟨by rw [pr _ (by decide), hR], by rw [pr _ (by decide), h1],
      by rw [pr _ (by decide), hz], by rw [pr _ (by decide), hwr], by rw [pc]; omega,
      MacroWord.Nav.navIn_append _ _ _ _ _ e2 (by rw [e1]; exact hxH),
      by rw [MacroWord.Nav.navFrom_append, e1, hagree _ hxH, pm]
         exact Prims.Repr_update w sEnc (Or.inr (by omega)) _ _ _ hrx,
      by rw [pc]; rw [hl] at hf; rw [Nat.add_assoc]; exact hf⟩, by rw [pc, hl]; omega⟩)
    (fun _ _ _ _ _ _ _ => trivial)

private theorem serCode_bt {hb H R : Nat} (hw : 0 < w) (hH : Fits w H) :
    ∀ (t : Ty S) (o : Nat) (π : List Bool) (v : t.denote),
      BlockAt p o (serCode t o π) →
      BlockTouched (spec := spec) w M p o (serCode t o π).length
        (SerPre w hb H R t v π) (fun c => c.data.regs rC + serLen w t v)
  | .unit, _, _, _, hc => simple_blockTouched [] hc rfl (fun _ _ _ => trivial)
  | .list _, _, _, _, hc => simple_blockTouched [] hc rfl (fun _ _ _ => trivial)
  | .tbl _, _, _, _, hc => simple_blockTouched [] hc rfl (fun _ _ _ => trivial)
  | .bool, o, π, v, hc =>
      simple_blockTouched (serCode (S := S) .bool o π) hc (by simp [serCode, isSimple])
        (fun c _ ⟨hR, h1, _, _, hHC, hn, _, _⟩ => by
          simp only [serCode, instrsTouchedBelow_append]
          have hd := navCode_data π c h1
          exact ⟨navCode_instrsTouchedBelow π h1 (hR ▸ hn) (by simp [serLen]; omega),
            by simp +decide [InstrsTouchedBelow, InstrTouchedBelow, hd, set_regs, serLen]⟩)
  | .nat, o, π, v, hc =>
      simple_blockTouched (serCode (S := S) .nat o π) hc (by simp [serCode, isSimple])
        (fun c _ ⟨hR, h1, _, _, hHC, hn, _, _⟩ => by
          simp only [serCode, instrsTouchedBelow_append]
          have hd := navCode_data π c h1
          exact ⟨navCode_instrsTouchedBelow π h1 (hR ▸ hn) (by simp [serLen]; omega),
            by simp +decide [InstrsTouchedBelow, InstrTouchedBelow, exec, hd, set_regs,
              RAMBinOp.eval, h1, serLen]⟩)
  | .base b, o, π, v, hc => by
      have hcA : BlockAt p o (navCode π ++ basePre) := hc.left
      have hcB : BlockAt p (o + (navCode π ++ basePre).length)
          (copyLoop (o + (navCode π ++ basePre).length)) := by
        simpa [List.length_append, Nat.add_assoc] using hc.right
      have hlen : (serCode (S := S) (.base b) o π).length = (navCode π ++ basePre).length + 7 := by
        simp [serCode, Nat.add_assoc]
      refine hlen ▸ (BlockPostTouched.param (fun c => c.data.regs rC + serLen w (Ty.base b) v)
        (fun B₀ => by
          have hP := simple_blockPostTouched (spec := spec) (w := w) (M := M) (navCode π ++ basePre) hcA (by simp [basePre, isSimple])
            (Pre := fun c => c.data.regs rC + serLen w (Ty.base b) v = B₀ ∧ SerPre w hb H R (.base b) v π c)
            (Post := fun c c' => c' = execs (navCode π ++ basePre) c) (B := fun _ => B₀)
            (fun c _ ⟨hB, hR, h1, _, _, hHC, hn, ⟨_, _, _, _, hxH, _⟩, _⟩ _ => by
              refine ⟨rfl, ?_⟩
              rw [instrsTouchedBelow_append]
              have hd := navCode_data π c h1
              exact ⟨navCode_instrsTouchedBelow π h1 (hR ▸ hn) (by simp only [serLen] at hB; omega),
                by simp [basePre, InstrsTouchedBelow, InstrTouchedBelow, set_regs, hd, hR]; simp only [serLen] at hB; omega⟩)
          exact (hP.seqC (copyLoop_bpt _ B₀ hcB) (fun c c₁ _ ⟨hB, hR, h1, hz, hwr, hHC, _, ⟨_, _, hm, _, hxH, _⟩, _⟩ e => by
            subst e
            obtain ⟨_, r2, r3, r4⟩ := basePre_regs π c h1
            rw [hR] at r2 r3; rw [hm, hwr, ← MacroWord.Ser.wordsFor_split hw] at r3
            have hrC1 := r4 rC (by decide) (by decide) (by decide)
            refine ⟨by rw [r4 rONE (by decide) (by decide) (by decide), h1],
              by rw [r4 rZ (by decide) (by decide) (by decide), hz],
              by rw [r2, hrC1, r3]; omega,
              by rw [hrC1, r3]; simp only [serLen] at hB; omega⟩)
            (fun _ _ _ _ _ _ _ => trivial)).mono (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial)
            (fun _ _ h => by rw [h.1]))).toBlockTouched
  | .opt t, o, π, v, hc => by
      have hc' : BlockAt p o (navCode π ++ iteC (.eq rX rZ) (o + (navCode π).length)
          (fun o' => [.store rC rONE, .bin .add rC rC rONE] ++ serCode t (o' + 2) (π ++ [false]))
          (fun _ => [.store rC rZ, .bin .add rC rC rONE])) := hc
      obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hc'.right
      have hlen : (serCode (.opt t) o π).length = (navCode π).length +
          ((2 + (serCode t (o + (navCode π).length + 1 + 2) (π ++ [false])).length) + 2 + 2) := by
        simp [serCode, iteC]; omega
      cases v with
      | none =>
          have hT' := simple_blockPostTouched (spec := spec) (w := w) (M := M)
            [.store rC rZ, .bin .add rC rC rONE] hT rfl
            (Pre := SerPre w hb H R (.opt t) none π) (Post := fun _ _ => True)
            (B := fun c => c.data.regs rC + serLen w (.opt t) none)
            (fun _ _ _ _ => ⟨trivial, by simp [InstrsTouchedBelow, InstrTouchedBelow, serLen]⟩)
          have hI := BlockPostTouched.ite (.eq rX rZ) hbr hj hT'
            (BlockPostTouched.vacuous (Pre := fun _ => False) (Post := fun _ _ => True) (B := fun _ => 0) (fun _ _ h => h))
            (Pre := fun c => SerPre w hb H R (.opt t) none π c ∧ c.data.regs rX = navFrom c.data.mem R π)
            (Post := fun _ _ => True) (B := fun c => c.data.regs rC + serLen w (.opt t) none)
            (fun _ _ h _ => ⟨serPre_goto _ h.1, le_rfl, fun _ _ => trivial⟩)
            (fun _ _ h hf => by
              have hrep : navFrom _ R π = 0 := h.1.2.2.2.2.2.2.1
              simp [condHolds, h.2, h.1.2.2.1, hrep] at hf)
          exact ((bpt_after_nav hc'.left hI).len_eq (by rw [hlen]; simp [serCode_length]; omega)).toBlockTouched
      | some a =>
          have hA := (serArm_bpt (hb := hb) (o + (navCode π).length + 1) rONE (.opt t) (some a) π t a false hE
            (serCode_bt hw hH t _ _ a (by simpa using hE.right))
            (fun _ h => by obtain ⟨-, -, -, -, -, -, ⟨-, -, h3, h4⟩, -⟩ := h; exact ⟨by simpa using (by omega : navFrom _ R π < H), by simpa using h4⟩)
            rfl hw hH).len_eq (len' := ([RAMInstr.store rC rONE, .bin .add rC rC rONE] ++
              serCode t (o + (navCode π).length + 1 + 2) (π ++ [false])).length) (by simp; omega)
          have hI := BlockPostTouched.ite (.eq rX rZ) hbr hj
            (BlockPostTouched.vacuous (Pre := fun _ => False) (Post := fun _ _ => True) (B := fun _ => 0) (fun _ _ h => h)) hA
            (Pre := fun c => SerPre w hb H R (.opt t) (some a) π c ∧ c.data.regs rX = navFrom c.data.mem R π)
            (Post := fun _ _ => True) (B := fun c => c.data.regs rC + serLen w (.opt t) (some a))
            (fun _ _ h ht => by simp only [condHolds, decide_eq_true_eq, h.2, h.1.2.2.1] at ht; have := h.1.2.2.2.2.2.2.1.1; omega)
            (fun _ _ h _ => ⟨serPre_goto _ h.1, le_rfl, fun _ _ => trivial⟩)
          exact ((bpt_after_nav hc'.left hI).len_eq (by rw [hlen]; simp [serCode_length]; omega)).toBlockTouched
  | .sum t u, o, π, v, hc => by
      have hc' : BlockAt p o (navCode π ++ ([.load rT rX] ++ iteC (.eq rT rZ)
          (o + (navCode π).length + 1)
          (fun o' => [.store rC rONE, .bin .add rC rC rONE] ++ serCode u (o' + 2) (π ++ [true]))
          (fun o' => [.store rC rZ, .bin .add rC rC rONE] ++ serCode t (o' + 2) (π ++ [true])))) := hc
      have hI0 : BlockAt p (o + (navCode π).length + 1) (iteC (.eq rT rZ) (o + (navCode π).length + 1)
          (fun o' => [.store rC rONE, .bin .add rC rC rONE] ++ serCode u (o' + 2) (π ++ [true]))
          (fun o' => [.store rC rZ, .bin .add rC rC rONE] ++ serCode t (o' + 2) (π ++ [true]))) :=
        hc'.right.right
      obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hI0
      have hlen : (serCode (.sum t u) o π).length = (navCode π).length + (1 +
          ((2 + (serCode u (o + (navCode π).length + 1 + 1 + 2) (π ++ [true])).length) + 2 +
            (2 + (serCode t (o + (navCode π).length + 1 +
              (2 + (serCode u (o + (navCode π).length + 1 + 1 + 2) (π ++ [true])).length) + 2 + 2)
              (π ++ [true])).length))) := by
        simp [serCode, iteC]; simp only [serCode_length]; omega
      have hLoad := (simple_blockPostTouched (spec := spec) (w := w) (M := M) [RAMInstr.load rT rX] hc'.right.left rfl
        (Pre := fun c => SerPre w hb H R (.sum t u) v π c ∧ c.data.regs rX = navFrom c.data.mem R π)
        (Post := fun c c' => c' = execs [RAMInstr.load rT rX] c)
        (B := fun c => c.data.regs rC + serLen w (.sum t u) v)
        (fun c _ ⟨hP, hx⟩ _ => ⟨rfl, by
          have h1 : navFrom c.data.mem R π < H := by cases v <;> (have := hP.2.2.2.2.2.2.1.2.2.1; omega)
          have hHC := hP.2.2.2.2.1
          simp [InstrsTouchedBelow, InstrTouchedBelow, hx]; omega⟩)).len_eq (rfl : _ = 1)
      have hI : BlockPostTouched (spec := spec) w M p (o + (navCode π).length + 1)
          ((2 + (serCode u (o + (navCode π).length + 1 + 1 + 2) (π ++ [true])).length) + 2 +
            (2 + (serCode t (o + (navCode π).length + 1 +
              (2 + (serCode u (o + (navCode π).length + 1 + 1 + 2) (π ++ [true])).length) + 2 + 2)
              (π ++ [true])).length))
          (fun c => SerPre w hb H R (.sum t u) v π c ∧ c.data.regs rX = navFrom c.data.mem R π ∧
            c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
          (fun _ _ => True) (fun c => c.data.regs rC + serLen w (.sum t u) v) := by
        cases v with
        | inl a =>
            have hA := (serArm_bpt (hb := hb) (H := H) (R := R) _ rZ (.sum t u) (.inl a) π t a true hT
              (serCode_bt hw hH t _ _ a (by simpa using hT.right))
              (fun _ h => by obtain ⟨-, -, -, -, -, -, ⟨-, -, h3, -, h5⟩, -⟩ := h; exact ⟨by simp; omega, by simpa using h5⟩)
              rfl hw hH).len_eq (len' := ([RAMInstr.store rC rZ, .bin .add rC rC rONE] ++
                serCode t (o + (navCode π).length + 1 + ([RAMInstr.store rC rONE, .bin .add rC rC rONE] ++
                  serCode u (o + (navCode π).length + 1 + 1 + 2) (π ++ [true])).length + 2 + 2) (π ++ [true])).length)
              (by simp [serCode_length]; omega)
            exact (BlockPostTouched.ite (.eq rT rZ) hbr hj hA
              (BlockPostTouched.vacuous (Pre := fun _ => False) (Post := fun _ _ => True) (B := fun _ => 0) (fun _ _ h => h))
              (fun _ _ h _ => ⟨serPre_goto _ h.1, le_rfl, fun _ _ => trivial⟩)
              (fun _ _ h hf => by simp [condHolds, h.2.2, h.1.2.2.1, h.1.2.2.2.2.2.2.1.2.2.2.1] at hf)).len_eq
              (by simp [serCode_length]; omega)
        | inr b =>
            have hA := (serArm_bpt (hb := hb) (H := H) (R := R) _ rONE (.sum t u) (.inr b) π u b true hE
              (serCode_bt hw hH u _ _ b (by simpa using hE.right))
              (fun _ h => by obtain ⟨-, -, -, -, -, -, ⟨-, -, h3, -, h5⟩, -⟩ := h; exact ⟨by simp; omega, by simpa using h5⟩)
              rfl hw hH).len_eq (len' := ([RAMInstr.store rC rONE, .bin .add rC rC rONE] ++
                serCode u (o + (navCode π).length + 1 + 1 + 2) (π ++ [true])).length)
              (by simp [serCode_length]; omega)
            exact (BlockPostTouched.ite (.eq rT rZ) hbr hj
              (BlockPostTouched.vacuous (Pre := fun _ => False) (Post := fun _ _ => True) (B := fun _ => 0) (fun _ _ h => h)) hA
              (fun _ _ h ht => by simp [condHolds, h.2.2, h.1.2.2.1, h.1.2.2.2.2.2.2.1.2.2.2.1] at ht)
              (fun _ _ h _ => ⟨serPre_goto _ h.1, le_rfl, fun _ _ => trivial⟩)).len_eq
              (by simp [serCode_length]; omega)
      have hLI := hLoad.seq hI (fun _ _ _ => le_rfl)
        (fun c c₁ _ ⟨hP, hx⟩ _ e => by
          subst e; obtain ⟨lm, lt, lr⟩ := load_data c
          exact ⟨⟨serPre_frameT lm lr hP, by rw [lr rX (by decide), lm]; exact hx, by rw [lt, lm, hx]⟩,
            by rw [lr rC (by decide)]⟩)
        (fun _ _ _ _ _ _ _ => trivial)
      exact ((bpt_after_nav hc'.left hLI).len_eq hlen.symm).toBlockTouched
  | .prod t u, o, π, v, hc => by
      have hc' : BlockAt p o (serCode t o (π ++ [false]) ++
          serCode u (o + (serCode t o (π ++ [false])).length) (π ++ [true])) := hc
      obtain ⟨_, hg1⟩ := ser_det_vf (spec := spec) (M := M) (p := p) (hb := hb) (R := R) hw hH t o (π ++ [false]) v.1 hc'.left
      obtain ⟨_, hg2⟩ := ser_det_vf (spec := spec) (M := M) (p := p) (hb := hb) (R := R) hw hH u _ (π ++ [true]) v.2 hc'.right
      have h1 := (BlockPostTouched.of_detB hg1 (serCode_bt hw hH t o (π ++ [false]) v.1 hc'.left)).mono
        (Pre' := SerPre w hb H R (.prod t u) v π)
        (Post' := fun c c' => SerPre w hb H R (.prod t u) v π c ∧ MacroWordCodecIface.SerPostVF w t v.1 c c')
        (B' := fun c => c.data.regs rC + serLen w (.prod t u) v)
        (fun _ _ h => serPre_fst h) (fun _ _ _ h _ hp => ⟨h, hp⟩) (fun _ _ _ => by simp [serLen])
      have h2 := BlockPostTouched.of_detB hg2 (serCode_bt hw hH u _ (π ++ [true]) v.2 hc'.right)
      exact ((h1.seq h2 (fun _ _ _ => le_rfl)
        (fun _ _ _ _ _ ⟨hp, hq⟩ => ⟨serPre_snd_vf hp hq, by obtain ⟨_, -, -, -, hc1, -⟩ := hq; rw [hc1]; simp [serLen]; omega⟩)
        (fun _ _ _ _ _ _ _ => trivial)).len_eq (by simp [serCode])).toBlockTouched

end Ser

/-- Touched sidecar predicate for a stack-free (`stk = 0`) `OpIface.SerI` instance. -/
abbrev SerIT {S : Sig} [SigCodec S] {w : Nat} {t : Ty S} (S0 : SerI w t) : Prop :=
  S0.stk = 0 ∧
  ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (v : t.denote),
    BlockAt p o (S0.code o) →
    BlockTouched (spec := spec) w M p o S0.len
      (SerIPre w hb t v S0.stk (S0.words v))
      (fun c => c.data.regs rC + S0.words v)

/-- **`serFlat` satisfies `SerIT`.** -/
theorem serFlat_BT {S : Sig} [SigCodec S] {w : Nat} (hw : 0 < w) (t : Ty S) (ht : tyFlat t) :
    SerIT (serFlat w hw t ht) := by
  refine ⟨rfl, fun {ι spec _ _} M p o hb v hc T c c' ⟨hpc, h1, h0, hwr, hle, hle', hr, hfit⟩ hc' => ?_⟩
  have hH : Fits w (c.data.regs regHp) := fits_mono hfit (by omega)
  have hbt := (serCode_length t o []) ▸
    serCode_bt (spec := spec) (M := M) (p := p) (hb := hb) (H := c.data.regs regHp)
      (R := c.data.regs rR) hw hH t o [] v hc
  exact hbt T c c' ⟨hpc, rfl, h1, h0, hwr, by omega, trivial, by simpa [navFrom] using hr, hfit⟩ hc'

/-! ## 4. Value-flat deserializer (`DesIPT`, `DesIT`, `desValFlat_BT`) -/

section Des

variable {S : Sig} [SigCodec S] {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

private theorem desSumArm_bpt {o : Nat} {ρ : List Bool} {b : Bool} {R : Nat}
    {t u t' : Ty S} {v : (Ty.sum t u).denote} {a : t'.denote} {tag : Nat} {ws'' : List Nat}
    {c₀ : RAMCfg numRegs} {B₀ : Nat}
    (h0 : DesPre w R (.sum t u) v ρ b (tag :: ws'') c₀)
    (ha_alloc : desAlloc w (.sum t u) v = 2 + desAlloc w t' a)
    (hB₀ : B₀ = c₀.data.regs regHp + desAlloc w (.sum t u) v + 1)
    (hChild : BlockTouched (spec := spec) w M p o (desCode t' o (ρ ++ [b]) true).length
      (DesPre w R t' a (ρ ++ [b]) true ws'') (fun c => c.data.regs regHp + desAlloc w t' a + 1))
    (hDet : ∃ g, DetB (spec := spec) w M p o (desCode t' o (ρ ++ [b]) true).length
      (DesPre w R t' a (ρ ++ [b]) true ws'') g (DesPost w R t' a (ρ ++ [b]) true ws'')
      (MacroWord.Des.desTime w t' a (ρ ++ [b]) true)) :
    BlockPostTouched (spec := spec) w M p o (desCode t' o (ρ ++ [b]) true).length
      (fun c₁ => c₁.data = (execs (sumP ρ b) c₀).data) (fun _ _ => True) (fun _ => B₀) := by
  obtain ⟨_, hg⟩ := hDet
  obtain ⟨m, -, hh, hs, hr⟩ := sumP_data ρ b c₀ h0.one
  rw [h0.hR] at m
  exact (BlockPostTouched.of_detB hg hChild).mono
    (fun c₁ _ e₁ => by
      have hf := h0.fit; rw [ha_alloc] at hf
      exact child_pre h0 t' a true 1 ws'' (by simp; omega)
        (fun i _ => by simp only [Nat.add_comm 1 i, List.getElem_cons_succ])
        (fun x hx hlt => by rw [e₁, m, Function.update_of_ne (by omega), Function.update_of_ne hx])
        (by have := h0.dlt; rw [e₁, m, Function.update_of_ne (by omega), Function.update_self])
        (by rw [e₁, hr rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0.hR])
        (by rw [e₁, hr rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0.one])
        (by rw [e₁, hr rZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0.zero])
        (by rw [e₁, hr rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0.wr])
        (by rw [e₁, hh]; simp) (by rw [e₁, hs])
        (by rw [e₁, hh]; exact fits_mono hf (by omega)))
    (fun _ _ _ _ _ _ => trivial)
    (fun c₁ _ e₁ => by rw [e₁, hh, hB₀, ha_alloc]; omega)

private theorem desCode_bt (hw : 0 < w) :
    ∀ (t : Ty S) (o : Nat) (ρ : List Bool) (b : Bool) (R : Nat) (v : t.denote) (ws : List Nat),
      ValFlat t v → ValFitsW w sEnc t v → t.LooseWordEnc w v ws →
      BlockAt p o (desCode t o ρ b) →
      BlockTouched (spec := spec) w M p o (desCode t o ρ b).length
        (DesPre w R t v ρ b ws) (fun c => c.data.regs regHp + desAlloc w t v + 1)
  | .unit, o, ρ, b, R, v, ws, _, _, _, hc =>
      simple_blockTouched (desCode (S := S) .unit o ρ b) hc (by simp [desCode, isSimple])
        (fun c _ hc0 => by
          obtain ⟨_, d1, _⟩ := dstCode_data ρ b c hc0.one
          have hdlt := hc0.dlt
          simp only [desCode, instrsTouchedBelow_append]
          exact ⟨dstCode_instrsTouchedBelow ρ b hc0.one (hc0.hR ▸ hc0.nav.navIn _ _) (by omega),
            by simp [InstrsTouchedBelow, InstrTouchedBelow, d1, hc0.hR]; omega⟩)
  | .bool, o, ρ, b, R, v, ws, _, _, he, hc => by
      have hws : ws = [if v then 1 else 0] := he; subst hws
      exact simple_blockTouched (desCode (S := S) .bool o ρ b) hc (by simp [desCode, isSimple])
        (fun c _ hc0 => by
          obtain ⟨_, d1, r1⟩ := dstCode_data ρ b c hc0.one
          have hsb := hc0.sb; have hdlt := hc0.dlt
          simp only [desCode, instrsTouchedBelow_append]
          exact ⟨dstCode_instrsTouchedBelow ρ b hc0.one (hc0.hR ▸ hc0.nav.navIn _ _) (by omega),
            by simp +decide [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, d1, hc0.hR,
                r1 rSB (by decide) (by decide)]; simp at hsb; omega⟩)
  | .nat, o, ρ, b, R, v, ws, _, hv, he, hc => by
      have hwl : 1 ≤ ws.length := by rcases nat_ws hw hv he with ⟨_, rfl⟩ | rfl <;> simp
      exact simple_blockTouched (desCode (S := S) .nat o ρ b) hc (by simp [desCode, isSimple])
        (fun c _ hc0 => by
          obtain ⟨_, d1, r1⟩ := dstCode_data ρ b c hc0.one
          have hsb := hc0.sb; have hdlt := hc0.dlt
          simp only [desCode, instrsTouchedBelow_append]
          exact ⟨dstCode_instrsTouchedBelow ρ b hc0.one (hc0.hR ▸ hc0.nav.navIn _ _) (by omega),
            by simp +decide [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
                d1, hc0.hR, r1 rSB (by decide) (by decide), r1 rONE (by decide) (by decide),
                hc0.one, desAlloc]; omega⟩)
  | .base bs, o, ρ, b, R, v, ws, _, _, he, hc => by
      obtain ⟨pw, hws, hpl, -⟩ := he
      set n := (sEnc bs v).length
      have hn' : ((SigCodec.codec bs).encode v).length = n := rfl
      rw [hn'] at hws hpl
      have hwl : ws.length = 1 + wordsFor w n := by rw [hws]; simp [hpl]; omega
      have hsplit : desCode (S := S) (.base bs) o ρ b =
          baseA ρ b ++ copyLoop (o + (baseA ρ b).length) ++ [.copy rSB rX, .copy regHp rC] := by
        simp only [desCode, baseA, List.append_assoc, List.length_append]; congr 3
      rw [hsplit] at hc
      have hlen : (desCode (S := S) (.base bs) o ρ b).length = (baseA ρ b).length + 7 + 2 := by
        rw [hsplit]; simp
      refine hlen ▸ (BlockPostTouched.param (fun c => c.data.regs regHp + desAlloc w (.base bs) v + 1)
        (fun B₀ => by
          have hA := simple_blockPostTouched (spec := spec) (w := w) (M := M) (baseA ρ b) hc.left.left (by simp [baseA, basePre, isSimple])
            (Pre := fun c => c.data.regs regHp + desAlloc w (.base bs) v + 1 = B₀ ∧ DesPre w R (.base bs) v ρ b ws c)
            (Post := fun c c' => c' = execs (baseA ρ b) c) (B := fun _ => B₀)
            (fun c _ ⟨hB, hc0⟩ _ => by
              have hsb := hc0.sb; have hdlt := hc0.dlt
              obtain ⟨_, d0, r0⟩ := dstCode_data ρ b c hc0.one
              refine ⟨rfl, ?_⟩
              rw [baseA, instrsTouchedBelow_append, instrsTouchedBelow_append]
              exact ⟨dstCode_instrsTouchedBelow ρ b hc0.one (hc0.hR ▸ hc0.nav.navIn _ _) (by omega),
                by simp +decide [InstrsTouchedBelow, InstrTouchedBelow, d0, hc0.hR]; omega,
                by simp +decide [basePre, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
                  r0 rSB (by decide) (by decide)]; omega⟩)
          have hAB := hA.seqC (copyLoop_bpt _ B₀ hc.left.right)
            (fun c c₁ _ ⟨hB, hc0⟩ e => by
              subst e
              obtain ⟨_, a2, a3, a4, _, a6⟩ := baseA_data ρ b c hc0.one
              rw [hc0.hR] at a4
              have hne : c.data.regs rSB ≠ dst c.data.mem R ρ b := by have := hc0.dsb; omega
              have hm1_sb : Function.update c.data.mem (dst c.data.mem R ρ b) (c.data.regs regHp)
                  (c.data.regs rSB) = n := by
                have hb0 := hc0.buf 0 (by omega)
                simp only [Function.update_of_ne hne, Nat.add_zero] at hb0 ⊢; rw [hb0]; simp [hws]
              have hrI : (execs (baseA ρ b) c).data.regs rI = 1 + wordsFor w n := by
                rw [a4, hm1_sb, hc0.wr, ← MacroWord.Ser.wordsFor_split hw]; omega
              have hsb := hc0.sb
              rw [hwl] at hsb
              refine ⟨by rw [a6 _ (by decide) (by decide) (by decide) (by decide) (by decide), hc0.one],
                by rw [a6 _ (by decide) (by decide) (by decide) (by decide) (by decide), hc0.zero],
                by rw [a2, a3, hrI]; omega,
                by rw [a2, hrI]; dsimp only [n]; simp only [desAlloc] at hB; omega⟩)
            (fun _ _ _ _ _ _ _ => trivial)
          have hC := simple_blockPostTouched (spec := spec) (w := w) (M := M) [.copy rSB rX, .copy regHp rC]
            (by simpa [Nat.add_assoc] using hc.right) rfl (Pre := fun _ => True) (Post := fun _ _ => True)
            (B := fun _ => B₀) (fun _ _ _ _ => ⟨trivial, by simp [InstrsTouchedBelow, InstrTouchedBelow]⟩)
          exact (hAB.seqC hC (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)).mono
            (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) (fun _ _ h => by rw [h.1]))).toBlockTouched
  | .opt t, o, ρ, b, R, v, ws, hvf, hv, he, hc => by
      have hc' : BlockAt p o (optP ρ b ++ iteC (.eq rT rZ) (o + (dstCode ρ b).length + 2)
          (fun o' => [.store rD regHp, .bin .add regHp regHp rONE] ++ desCode t (o' + 2) (ρ ++ [b]) false)
          (fun _ => [.store rD rZ])) := by
        have := hc; simp only [desCode] at this; rwa [optP, List.append_assoc]
      have ho : o + (optP ρ b).length = o + (dstCode ρ b).length + 2 := by simp [optP]; omega
      obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (ho ▸ hc'.right)
      have hlen : (desCode (.opt t) o ρ b).length = (optP ρ b).length +
          ((2 + (desCode t (o + (dstCode ρ b).length + 2 + 1 + 2) (ρ ++ [b]) false).length) + 2 + 1) := by
        simp [desCode, optP, iteC, desCode_length]; omega
      refine hlen ▸ (BlockPostTouched.param (fun c => c) (fun c₀ => by
        set B₀ := c₀.data.regs regHp + desAlloc w (.opt t) v + 1
        have hD0 := simple_blockPostTouched (spec := spec) (w := w) (M := M) (optP ρ b) hc'.left (by simp [optP, isSimple])
          (Pre := fun c => c = c₀ ∧ DesPre w R (.opt t) v ρ b ws c)
          (Post := fun _ c₁ => c₁.data = (execs (optP ρ b) c₀).data) (B := fun _ => B₀)
          (fun c _ ⟨e, h0⟩ _ => by
            subst e
            have hsb := h0.sb
            have hws_pos : 1 ≤ ws.length := by cases v with | none => rw [he]; simp | some _ => obtain ⟨_, rfl, _⟩ := he; simp
            obtain ⟨_, _, r0⟩ := dstCode_data ρ b c h0.one
            refine ⟨rfl, ?_⟩
            rw [optP, instrsTouchedBelow_append]
            exact ⟨dstCode_instrsTouchedBelow ρ b h0.one (h0.hR ▸ h0.nav.navIn _ _) (by omega),
              by simp +decide [InstrsTouchedBelow, InstrTouchedBelow, r0 rSB (by decide) (by decide)]; omega⟩)
        have hI : BlockPostTouched (spec := spec) w M p (o + (optP ρ b).length)
            ((2 + (desCode t (o + (dstCode ρ b).length + 2 + 1 + 2) (ρ ++ [b]) false).length) + 2 + 1)
            (fun c₁ => DesPre w R (.opt t) v ρ b ws c₀ ∧ c₁.data = (execs (optP ρ b) c₀).data)
            (fun _ _ => True) (fun _ => B₀) := by
          refine BlockPostTouched.of_exists (α := PLift (DesPre w R (.opt t) v ρ b ws c₀))
            (Pre := fun _ c₁ => c₁.data = (execs (optP ρ b) c₀).data) (Post := fun _ _ => True)
            (fun ⟨h0⟩ => ?_) |>.mono (fun _ _ ⟨h0, hd⟩ => ⟨⟨h0⟩, hd⟩) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ => le_rfl)
          obtain ⟨m1, d1, t1, s1, r1⟩ := optP_data ρ b c₀ h0.one
          rw [h0.hR] at d1
          cases v with
          | none =>
              have hws : ws = [0] := he; subst hws
              have hT' := simple_blockPostTouched (spec := spec) (w := w) (M := M) [.store rD rZ] hT rfl
                (Pre := fun c₁ => c₁.data = (execs (optP ρ b) c₀).data) (Post := fun _ _ => True) (B := fun _ => B₀)
                (fun c₁ _ e₁ _ => ⟨trivial, by have hdlt := h0.dlt; simp [InstrsTouchedBelow, InstrTouchedBelow, e₁, d1]; omega⟩)
              exact ((BlockPostTouched.ite (.eq rT rZ)
                (Pre := fun c₁ => c₁.data = (execs (optP ρ b) c₀).data) (Post := fun _ _ => True) (B := fun _ => B₀)
                hbr hj hT'
                (BlockPostTouched.vacuous (Pre := fun _ => False) (Post := fun _ _ => True) (B := fun _ => 0) (fun _ _ h => h))
                (fun _ _ e₁ _ => ⟨e₁, le_rfl, fun _ _ => trivial⟩)
                (fun _ _ e₁ hf => by
                  have hb0 := h0.buf 0 (by simp)
                  simp only [condHolds, decide_eq_false_iff_not, e₁, t1,
                    r1 rZ (by decide) (by decide) (by decide) (by decide), h0.zero] at hf
                  exact False.elim (hf (by simpa using hb0)))).len_eq (by simp; omega)).off_eq ho.symm
          | some a =>
              obtain ⟨ws', rfl, henc'⟩ := he
              have hE' : BlockAt p (o + (dstCode ρ b).length + 2 + 1)
                  ([.store rD regHp, .bin .add regHp regHp rONE] ++
                    desCode t (o + (dstCode ρ b).length + 2 + 1 + 2) (ρ ++ [b]) false) := hE
              obtain ⟨_, hgC⟩ := des_det_valFlat (spec := spec) (M := M) (p := p) hw t _ _ _ R a ws' hvf hv henc' hE'.right
              have hLink := simple_blockPostTouched (spec := spec) (w := w) (M := M) [.store rD regHp, .bin .add regHp regHp rONE] hE'.left rfl
                (Pre := fun c₁ => c₁.data = (execs (optP ρ b) c₀).data)
                (Post := fun _ c₂ => c₂.data = (execs [.store rD regHp, .bin .add regHp regHp rONE] (execs (optP ρ b) c₀)).data)
                (B := fun _ => B₀)
                (fun c₁ _ e₁ _ => ⟨by simp [execs_cons, execs_nil, exec, e₁],
                  by have hdlt := h0.dlt; simp [InstrsTouchedBelow, InstrTouchedBelow, e₁, d1]; omega⟩)
              have hC := (BlockPostTouched.of_detB hgC (desCode_bt hw t _ _ _ R a ws' hvf hv henc' hE'.right)).mono
                (Pre' := fun c₂ => c₂.data = (execs [.store rD regHp, .bin .add regHp regHp rONE] (execs (optP ρ b) c₀)).data)
                (Post' := fun _ _ => True) (B' := fun _ => B₀)
                (fun c₂ _ e₂ => by
                  have h11 : (execs (optP ρ b) c₀).data.regs rONE = 1 := by
                    rw [r1 rONE (by decide) (by decide) (by decide) (by decide), h0.one]
                  obtain ⟨lm, lh, lr⟩ := link_data (execs (optP ρ b) c₀) h11
                  have hf := h0.fit; simp only [desAlloc] at hf
                  exact child_pre h0 t a false 1 ws' (by simp; omega)
                    (fun i _ => by simp only [Nat.add_comm 1 i, List.getElem_cons_succ])
                    (fun x hx _ => by rw [e₂, lm, d1, m1, Function.update_of_ne hx])
                    (by rw [e₂, lm, d1, Function.update_self, r1 regHp (by decide) (by decide) (by decide) (by decide)])
                    (by rw [e₂, lr rR (by decide), r1 rR (by decide) (by decide) (by decide) (by decide), h0.hR])
                    (by rw [e₂, lr rONE (by decide), h11])
                    (by rw [e₂, lr rZ (by decide), r1 rZ (by decide) (by decide) (by decide) (by decide), h0.zero])
                    (by rw [e₂, lr rWR (by decide), r1 rWR (by decide) (by decide) (by decide) (by decide), h0.wr])
                    (by rw [e₂, lh, r1 regHp (by decide) (by decide) (by decide) (by decide)]; simp)
                    (by rw [e₂, lr rSB (by decide), s1])
                    (by rw [e₂, lh, r1 regHp (by decide) (by decide) (by decide) (by decide)]; exact fits_mono hf (by omega)))
                (fun _ _ _ _ _ _ => trivial)
                (fun c₂ _ e₂ => by
                  have h11 : (execs (optP ρ b) c₀).data.regs rONE = 1 := by
                    rw [r1 rONE (by decide) (by decide) (by decide) (by decide), h0.one]
                  obtain ⟨_, lh, _⟩ := link_data (execs (optP ρ b) c₀) h11
                  rw [e₂, lh, r1 regHp (by decide) (by decide) (by decide) (by decide)]; simp only [B₀, desAlloc]; omega)
              have hLC := (hLink.seqC hC (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => trivial)).len_eq
                (len' := ([RAMInstr.store rD regHp, .bin .add regHp regHp rONE] ++
                  desCode t (o + (dstCode ρ b).length + 2 + 1 + 2) (ρ ++ [b]) false).length) (by simp; omega)
              exact ((BlockPostTouched.ite (.eq rT rZ)
                (Pre := fun c₁ => c₁.data = (execs (optP ρ b) c₀).data) (Post := fun _ _ => True) (B := fun _ => B₀)
                hbr hj
                (BlockPostTouched.vacuous (Pre := fun _ => False) (Post := fun _ _ => True) (B := fun _ => 0) (fun _ _ h => h)) hLC
                (fun _ _ e₁ ht => by
                  have hb0 := h0.buf 0 (by simp)
                  simp only [condHolds, decide_eq_true_eq, e₁, t1,
                    r1 rZ (by decide) (by decide) (by decide) (by decide), h0.zero] at ht
                  simp at hb0; omega)
                (fun _ _ e₁ _ => ⟨e₁, le_rfl, fun _ _ => trivial⟩)).len_eq (by simp; omega)).off_eq ho.symm
        exact (hD0.seqC hI (fun _ _ _ ⟨e, h0⟩ hd => ⟨e ▸ h0, hd⟩) (fun _ _ _ _ _ _ _ => trivial)).mono
          (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) (fun _ _ ⟨e, _⟩ => by subst e; exact le_rfl))).toBlockTouched
  | .sum t u, o, ρ, b, R, v, ws, hvf, hv, he, hc => by
      have hc' : BlockAt p o (sumP ρ b ++ iteC (.eq rT rZ) (o + (dstCode ρ b).length + 7)
          (fun o' => desCode u o' (ρ ++ [b]) true) (fun o' => desCode t o' (ρ ++ [b]) true)) := by
        have := hc; simp only [desCode] at this; rwa [sumP, List.append_assoc]
      have ho : o + (sumP ρ b).length = o + (dstCode ρ b).length + 7 := by simp [sumP]; omega
      obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (ho ▸ hc'.right)
      have hlen : (desCode (.sum t u) o ρ b).length = (sumP ρ b).length +
          ((desCode u (o + (dstCode ρ b).length + 7 + 1) (ρ ++ [b]) true).length + 2 +
            (desCode t (o + (dstCode ρ b).length + 7 +
              (desCode u (o + (dstCode ρ b).length + 7 + 1) (ρ ++ [b]) true).length + 2) (ρ ++ [b]) true).length) := by
        simp [desCode, sumP, iteC, desCode_length]; omega
      refine hlen ▸ (BlockPostTouched.param (fun c => c) (fun c₀ => by
        set B₀ := c₀.data.regs regHp + desAlloc w (.sum t u) v + 1
        have hD0 := simple_blockPostTouched (spec := spec) (w := w) (M := M) (sumP ρ b) hc'.left (by simp [sumP, isSimple])
          (Pre := fun c => c = c₀ ∧ DesPre w R (.sum t u) v ρ b ws c)
          (Post := fun _ c₁ => c₁.data = (execs (sumP ρ b) c₀).data) (B := fun _ => B₀)
          (fun c _ ⟨e, h0⟩ _ => by
            subst e
            have hsb := h0.sb; have hdlt := h0.dlt
            have hws_pos : 1 ≤ ws.length := by cases v <;> (obtain ⟨_, rfl, _⟩ := he; simp)
            have h2 : 2 ≤ desAlloc w (.sum t u) v := by cases v <;> simp [desAlloc]
            obtain ⟨_, d0, r0⟩ := dstCode_data ρ b c h0.one
            refine ⟨rfl, ?_⟩
            rw [sumP, instrsTouchedBelow_append]
            exact ⟨dstCode_instrsTouchedBelow ρ b h0.one (h0.hR ▸ h0.nav.navIn _ _) (by omega),
              by simp +decide [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
                d0, h0.hR, r0 regHp (by decide) (by decide), r0 rSB (by decide) (by decide),
                r0 rONE (by decide) (by decide), h0.one]; omega⟩)
        have hI : BlockPostTouched (spec := spec) w M p (o + (sumP ρ b).length)
            ((desCode u (o + (dstCode ρ b).length + 7 + 1) (ρ ++ [b]) true).length + 2 +
              (desCode t (o + (dstCode ρ b).length + 7 +
                (desCode u (o + (dstCode ρ b).length + 7 + 1) (ρ ++ [b]) true).length + 2) (ρ ++ [b]) true).length)
            (fun c₁ => DesPre w R (.sum t u) v ρ b ws c₀ ∧ c₁.data = (execs (sumP ρ b) c₀).data)
            (fun _ _ => True) (fun _ => B₀) := by
          refine BlockPostTouched.of_exists (α := PLift (DesPre w R (.sum t u) v ρ b ws c₀))
            (Pre := fun _ c₁ => c₁.data = (execs (sumP ρ b) c₀).data) (Post := fun _ _ => True)
            (fun ⟨h0⟩ => ?_) |>.mono (fun _ _ ⟨h0, hd⟩ => ⟨⟨h0⟩, hd⟩) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ => le_rfl)
          cases v with
          | inl a =>
              obtain ⟨ws', rfl, henc'⟩ := he
              have hArm := desSumArm_bpt h0 rfl rfl
                (desCode_bt hw t _ _ _ R a ws' hvf hv henc' hT)
                (des_det_valFlat hw t _ _ _ R a ws' hvf hv henc' hT)
              exact (BlockPostTouched.ite (.eq rT rZ)
                (Pre := fun c₁ => c₁.data = (execs (sumP ρ b) c₀).data) (Post := fun _ _ => True) (B := fun _ => B₀)
                hbr hj hArm
                (BlockPostTouched.vacuous (Pre := fun _ => False) (Post := fun _ _ => True) (B := fun _ => 0) (fun _ _ h => h))
                (fun _ _ e₁ _ => ⟨e₁, le_rfl, fun _ _ => trivial⟩)
                (fun _ _ e₁ hf => by obtain ⟨t1, z1⟩ := sumP_tag ρ b c₀ h0; simp [condHolds, e₁, t1, z1] at hf)).off_eq ho.symm
          | inr a =>
              obtain ⟨ws', rfl, henc'⟩ := he
              have hArm := desSumArm_bpt h0 rfl rfl
                (desCode_bt hw u _ _ _ R a ws' hvf hv henc' hE)
                (des_det_valFlat hw u _ _ _ R a ws' hvf hv henc' hE)
              exact (BlockPostTouched.ite (.eq rT rZ)
                (Pre := fun c₁ => c₁.data = (execs (sumP ρ b) c₀).data) (Post := fun _ _ => True) (B := fun _ => B₀)
                hbr hj
                (BlockPostTouched.vacuous (Pre := fun _ => False) (Post := fun _ _ => True) (B := fun _ => 0) (fun _ _ h => h)) hArm
                (fun _ _ e₁ ht => by obtain ⟨t1, z1⟩ := sumP_tag ρ b c₀ h0; simp [condHolds, e₁, t1, z1] at ht)
                (fun _ _ e₁ _ => ⟨e₁, le_rfl, fun _ _ => trivial⟩)).off_eq ho.symm
        exact (hD0.seqC hI (fun _ _ _ ⟨e, h0⟩ hd => ⟨e ▸ h0, hd⟩) (fun _ _ _ _ _ _ _ => trivial)).mono
          (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) (fun _ _ ⟨e, _⟩ => by subst e; exact le_rfl))).toBlockTouched
  | .prod t u, o, ρ, b, R, v, ws, hvf, hv, he, hc => by
      obtain ⟨w1, w2, rfl, he1, he2⟩ := he
      set o1 := o + (dstCode ρ b).length + 3
      have hc' : BlockAt p o (prodP ρ b ++ (desCode t o1 (ρ ++ [b]) false ++
          desCode u (o1 + (desCode t o1 (ρ ++ [b]) false).length) (ρ ++ [b]) true)) := by
        have := hc; simp only [desCode] at this; rwa [prodP, List.append_assoc]
      have ho : o + (prodP ρ b).length = o1 := by simp [prodP, o1]; omega
      have hI : BlockAt p o1 _ := ho ▸ hc'.right
      obtain ⟨_, hg1⟩ := des_det_valFlat (spec := spec) (M := M) (p := p) hw t o1 (ρ ++ [b]) false R v.1 w1 hvf.1 hv.1 he1 hI.left
      obtain ⟨_, hg2⟩ := des_det_valFlat (spec := spec) (M := M) (p := p) hw u _ (ρ ++ [b]) true R v.2 w2 hvf.2 hv.2 he2 hI.right
      have h1 := BlockPostTouched.of_detB hg1 (desCode_bt hw t o1 (ρ ++ [b]) false R v.1 w1 hvf.1 hv.1 he1 hI.left)
      have h2 := BlockPostTouched.of_detB hg2 (desCode_bt hw u _ (ρ ++ [b]) true R v.2 w2 hvf.2 hv.2 he2 hI.right)
      have hlen : (desCode (.prod t u) o ρ b).length = (prodP ρ b).length +
          ((desCode t o1 (ρ ++ [b]) false).length + (desCode u (o1 + (desCode t o1 (ρ ++ [b]) false).length) (ρ ++ [b]) true).length) := by
        simp [desCode, prodP, desCode_length]; omega
      refine hlen ▸ (BlockPostTouched.param (fun c => c) (fun c₀ => by
        set B₀ := c₀.data.regs regHp + desAlloc w (.prod t u) v + 1
        have hD0 := simple_blockPostTouched (spec := spec) (w := w) (M := M) (prodP ρ b) hc'.left (by simp [prodP, isSimple])
          (Pre := fun c => c = c₀ ∧ DesPre w R (.prod t u) v ρ b (w1 ++ w2) c)
          (Post := fun _ c₁ => c₁ = execs (prodP ρ b) c₀) (B := fun _ => B₀)
          (fun c _ ⟨e, h0⟩ _ => by
            subst e
            have hdlt := h0.dlt
            obtain ⟨_, d0, _⟩ := dstCode_data ρ b c h0.one
            refine ⟨rfl, ?_⟩
            rw [prodP, instrsTouchedBelow_append]
            exact ⟨dstCode_instrsTouchedBelow ρ b h0.one (h0.hR ▸ h0.nav.navIn _ _) (by omega),
              by simp +decide [InstrsTouchedBelow, InstrTouchedBelow, d0, h0.hR]; simp only [B₀, desAlloc]; omega⟩)
        have h12 : BlockPostTouched (spec := spec) w M p (o + (prodP ρ b).length)
            ((desCode t o1 (ρ ++ [b]) false).length +
              (desCode u (o1 + (desCode t o1 (ρ ++ [b]) false).length) (ρ ++ [b]) true).length)
            (fun c₁ => DesPre w R (.prod t u) v ρ b (w1 ++ w2) c₀ ∧ c₁ = execs (prodP ρ b) c₀)
            (fun _ _ => True) (fun _ => B₀) := by
          refine BlockPostTouched.of_exists (α := PLift (DesPre w R (.prod t u) v ρ b (w1 ++ w2) c₀))
            (Pre := fun _ c₁ => c₁ = execs (prodP ρ b) c₀) (Post := fun _ _ => True)
            (fun ⟨h0⟩ => ?_) |>.mono (fun _ _ ⟨h0, e⟩ => ⟨⟨h0⟩, e⟩) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ => le_rfl)
          obtain ⟨m, hh, hr⟩ := prodP_data ρ b c₀ h0.one
          rw [h0.hR] at m
          have hfa : Fits w (c₀.data.regs regHp + 2 + desAlloc w t v.1 + desAlloc w u v.2 + 2) := by
            have hf := h0.fit; simp only [desAlloc] at hf; exact fits_mono hf (by omega)
          have hpre1 : DesPre w R t v.1 (ρ ++ [b]) false w1 (execs (prodP ρ b) c₀) :=
            child_pre h0 t v.1 false 0 w1 (by simp)
              (fun i _ => by simp only [Nat.zero_add]; rw [List.getElem_append_left])
              (fun x hx _ => by rw [m, Function.update_of_ne hx])
              (by rw [m, Function.update_self])
              (by rw [hr rR (by decide) (by decide) (by decide), h0.hR])
              (by rw [hr rONE (by decide) (by decide) (by decide), h0.one])
              (by rw [hr rZ (by decide) (by decide) (by decide), h0.zero])
              (by rw [hr rWR (by decide) (by decide) (by decide), h0.wr])
              (by rw [hh]; simp) (by rw [hr rSB (by decide) (by decide) (by decide)]; simp)
              (by rw [hh]; exact fits_mono hfa (by omega))
          have h1' := h1.mono (Pre' := fun c => c = execs (prodP ρ b) c₀)
            (Post' := fun _ c₂ => DesPost w R t v.1 (ρ ++ [b]) false w1 (execs (prodP ρ b) c₀) c₂)
            (B' := fun _ => B₀)
            (fun _ _ e => e ▸ hpre1) (fun _ _ _ e _ hq => e ▸ hq)
            (fun _ _ e => by subst e; rw [hh]; simp only [B₀, desAlloc]; omega)
          have h2' := h2.mono
            (Pre' := fun c₂ => DesPost w R t v.1 (ρ ++ [b]) false w1 (execs (prodP ρ b) c₀) c₂)
            (Post' := fun _ _ => True) (B' := fun _ => B₀)
            (fun _ _ hq => by
              obtain ⟨q1, q2, q3, _, _, q6, q7⟩ := post_one h0 t v.1 false w1 2
                (fun x hx _ => by rw [m, Function.update_of_ne hx])
                (by rw [m, Function.update_self]) hh (by simp) hq
              exact child_pre h0 u v.2 true w1.length w2 (by simp)
                (fun i _ => by rw [List.getElem_append_right (by omega)]; congr 1; omega)
                (fun x hx hlt => q6 x hx (Or.inl hlt)) q3
                (by rw [q7 rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr rR (by decide) (by decide) (by decide), h0.hR])
                (by rw [q7 rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr rONE (by decide) (by decide) (by decide), h0.one])
                (by rw [q7 rZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr rZ (by decide) (by decide) (by decide), h0.zero])
                (by rw [q7 rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr rWR (by decide) (by decide) (by decide), h0.wr])
                (by rw [q1]; simp; omega)
                (by rw [q2, hr rSB (by decide) (by decide) (by decide)])
                (by rw [q1]; exact fits_mono hfa (by omega)))
            (fun _ _ _ _ _ _ => trivial)
            (fun _ _ hq => by rw [hq.1, hh]; simp only [B₀, desAlloc]; omega)
          exact ho ▸ h1'.seqC h2' (fun _ _ _ _ hq => hq) (fun _ _ _ _ _ _ _ => trivial)
        exact (hD0.seqC h12 (fun _ _ _ ⟨e, h0⟩ e1 => ⟨e ▸ h0, e1⟩) (fun _ _ _ _ _ _ _ => trivial)).mono
          (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) (fun _ _ ⟨e, _⟩ => by subst e; exact le_rfl))).toBlockTouched
  | .list _, _, _, _, _, _, _, hvf, _, _, _ => hvf.elim
  | .tbl _, _, _, _, _, _, _, hvf, _, _, _ => hvf.elim

end Des

/-- Touched sidecar predicate for `QueryCodec.DesIP`. -/
abbrev DesIPT {S : Sig} [SigCodec S] {w : Nat} {t : Ty S} {P : t.denote → Prop}
    (D0 : DesIP w t P) : Prop :=
  ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o : Nat) (v : t.denote) (ws : List Nat),
    P v → ValFitsW w sEnc t v → t.LooseWordEnc w v ws → BlockAt p o (D0.code o) →
    BlockTouched (spec := spec) w M p o D0.len
      (DesIPre w ws (D0.alloc v))
      (fun c => c.data.regs regHp + D0.alloc v + 1)

/-- Touched sidecar predicate for `OpIface.DesI`. -/
abbrev DesIT {S : Sig} [SigCodec S] {w : Nat} {t : Ty S} (D0 : DesI w t) : Prop :=
  ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o : Nat) (v : t.denote) (ws : List Nat),
    ValFitsW w sEnc t v → t.LooseWordEnc w v ws → BlockAt p o (D0.code o) →
    BlockTouched (spec := spec) w M p o D0.len
      (DesIPre w ws (D0.alloc v))
      (fun c => c.data.regs regHp + D0.alloc v + 1)

theorem DesIT.toDesIPT {S : Sig} [SigCodec S] {w : Nat} {t : Ty S} {D0 : DesI w t}
    (h : DesIT D0) : DesIPT (DesI.toDesIP D0) :=
  fun M p o v ws _ hv he hc => h M p o v ws hv he hc

/-- **`desValFlat` satisfies `DesIPT`.** -/
theorem desValFlat_BT {S : Sig} [SigCodec S] {w : Nat} (hw : 0 < w) (t : Ty S) :
    DesIPT (desValFlat w hw t) := by
  intro ι spec _ _ M p o v ws hvf hv he hc T c c' ⟨hpc, h1, h0, hwr, hlt, hsb, hds, hbuf, hfit⟩ hc'
  have hbt := (desCode_length t o [] false) ▸
    desCode_bt (spec := spec) (M := M) (p := p) hw t o [] false (c.data.regs rR) v ws hvf hv he hc
  have hd : ∀ (mem : Nat → Nat), dst mem (c.data.regs rR) [] false = c.data.regs rR :=
    fun _ => by simp [dst, navFrom]
  exact hbt T c c' ⟨hpc, ⟨rfl, h1, h0, hwr, trivial, by rw [hd]; exact hlt, hsb,
    by rw [hd]; exact hds, hbuf, hfit⟩⟩ hc'

/-! ## 5. Shared codec/phase contracts, wrappers, and `shift1Code` -/

section Wrappers

variable {S : Sig} {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- Frame/register-parametric serializer block contract paired with `BlockTouched`
(`< c.data.regs cur + tS v`). -/
@[expose] def SerFOKT (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len hb : Nat) (src cur lenR : Fin numRegs)
    (Keep : Fin numRegs → Prop) (t : Ty S) (tS : t.denote → Nat)
    (Out : Nat → List Nat → t.denote → Prop) : Prop :=
  SerFOK (spec := spec) w M enc p o len hb src cur lenR Keep t tS Out ∧
  ∀ v : t.denote,
    BlockTouched (spec := spec) w M p o len
      (SerFPre w enc hb src cur (tS v) t v)
      (fun c => c.data.regs cur + tS v)

/-- Frame/register-parametric deserializer block contract paired with `BlockTouched`
(`< c.data.regs regHp + tD bs.length`). -/
@[expose] def DesFOKT (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len hb : Nat) (inp inLen dstR : Fin numRegs)
    (Keep : Fin numRegs → Prop) (t : Ty S) (tD : Nat → Nat)
    (In : List Bool → t.denote → Prop) : Prop :=
  DesFOK (spec := spec) w M enc p o len hb inp inLen dstR Keep t tD In ∧
  ∀ bs v, In bs v →
    BlockTouched (spec := spec) w M p o len
      (DesFPre w hb inp inLen (tD bs.length) bs)
      (fun c => c.data.regs regHp + tD bs.length)

/-- Phase deserializer contract paired with `BlockTouched` (`< c.data.regs regHp + tD`). -/
@[expose] def DesOKT (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len HB tD : Nat) (t : Ty S)
    (In : List Bool → t.denote → Prop) : Prop :=
  Phase.DesOK (spec := spec) w M enc p o len HB tD t In ∧
  ∀ bs v, In bs v →
    BlockTouched (spec := spec) w M p o len
      (Phase.DesPre w HB tD bs)
      (fun c => c.data.regs regHp + tD)

/-- Predicate-guarded phase serializer contract paired with `BlockTouched`
(`< c.data.regs regHp + tS ≤ Hmax + tS`). -/
@[expose] def SerOKPT (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len HB Hmax tS : Nat) (t : Ty S)
    (P : t.denote → Prop) (Out : List Bool → t.denote → Prop) : Prop :=
  SerOKP (spec := spec) w M enc p o len HB Hmax tS t P Out ∧
  ∀ v : t.denote, P v →
    BlockTouched (spec := spec) w M p o len
      (Phase.SerPre w enc HB Hmax tS t v)
      (fun c => c.data.regs regHp + tS)

/-- Unguarded phase serializer contract paired with `BlockTouched`. -/
@[expose] def SerOKT (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len HB Hmax tS : Nat) (t : Ty S)
    (Out : List Bool → t.denote → Prop) : Prop :=
  Phase.SerOK (spec := spec) w M enc p o len HB Hmax tS t Out ∧
  ∀ v : t.denote,
    BlockTouched (spec := spec) w M p o len
      (Phase.SerPre w enc HB Hmax tS t v)
      (fun c => c.data.regs regHp + tS)

theorem SerOKT.toSerOKPT {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len HB Hmax tS : Nat} {t : Ty S}
    {P : t.denote → Prop} {Out : List Bool → t.denote → Prop}
    (h : SerOKT (spec := spec) w M enc p o len HB Hmax tS t Out) :
    SerOKPT (spec := spec) w M enc p o len HB Hmax tS t P Out :=
  ⟨serOKP_of_serOK h.1, fun v _ => h.2 v⟩

private theorem bpt_pro_body_epi {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    {o lP lB lE len : Nat} (pro epi : List (RAMInstr numRegs))
    {Pre PreB : RAMCfg numRegs → Prop} {PostB : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {B BB : RAMCfg numRegs → Nat}
    (hlP : pro.length = lP) (hlE : epi.length = lE) (hlen : lP + lB + lE = len)
    (hpro : BlockAt p o pro) (hsimpP : isSimpleAll pro = true)
    (hepi : BlockAt p (o + lP + lB) epi) (hsimpE : isSimpleAll epi = true)
    (hB : BlockPostTouched (spec := spec) w M p (o + lP) lB PreB PostB BB)
    (h1 : ∀ c, c.pc = o → Pre c →
      InstrsTouchedBelow (B c) pro c ∧ PreB (execs pro c) ∧ BB (execs pro c) ≤ B c)
    (h2 : ∀ c c₂, c.pc = o → Pre c → PostB (execs pro c) c₂ →
      InstrsTouchedBelow (B c) epi c₂) :
    BlockTouched (spec := spec) w M p o len Pre B := by
  refine (BlockPostTouched.param (fun c => c) (fun c₀ => by
    have hP₀ := (simple_blockPostTouched (spec := spec) (w := w) (M := M) pro hpro hsimpP
      (Pre := fun c => c = c₀ ∧ Pre c) (Post := fun _ c₁ => c₁ = execs pro c₀) (B := fun _ => B c₀)
      (fun c hpc ⟨e, hc⟩ _ => by subst e; exact ⟨rfl, (h1 c hpc hc).1⟩)).len_eq hlP
    have hPB₀ := hP₀.seq hB (fun _ _ _ => le_rfl)
      (fun c c₁ hpc ⟨e, hc⟩ _ e₁ => by subst e; subst e₁; exact (h1 c hpc hc).2)
      (fun _ _ _ _ _ e₁ hp => e₁ ▸ hp)
    have hE₀ := (simple_blockPostTouched (spec := spec) (w := w) (M := M) epi hepi hsimpE
      (Pre := fun c₂ => c₀.pc = o ∧ Pre c₀ ∧ PostB (execs pro c₀) c₂)
      (Post := fun _ _ => True) (B := fun _ => B c₀)
      (fun c₂ _ ⟨hpc₀, hc₀, hp⟩ _ => ⟨trivial, h2 c₀ c₂ hpc₀ hc₀ hp⟩)).len_eq hlE
    exact ((hPB₀.seqC (hE₀.off_eq (Nat.add_assoc o lP lB))
      (fun c _ hpc ⟨e, hc⟩ hp => by subst e; exact ⟨hpc, hc, hp⟩)
      (fun _ _ _ _ _ _ _ => trivial)).len_eq hlen).mono
      (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) (fun _ _ ⟨e, _⟩ => by subst e; exact le_rfl))).toBlockTouched

section MacroWordWrappers

variable [SigCodec S]

/-- **Tagged `SerIT` → `SerFOKT`.** -/
theorem SerIT.toSerFOKT_tag {w tag : Nat} (hw : 0 < w) (htag : Fits w tag) {t : Ty S}
    {S0 : SerI w t} (hS0 : SerIT S0) (M : RAMMacros) (p : RAMProgram numRegs) (o hb : Nat)
    (hblk : BlockAt p o (serWrapTagCode w tag S0.code o)) :
    SerFOKT (spec := spec) w M sEnc p o (S0.len + 11) hb regX regC QueryG.regQ SerKeep t
      (serWrapTagTime w S0) (SerWrapTagOut w tag S0) := by
  refine ⟨QueryCodec.SerI.toSerFOK_tag hw htag S0 hS0.1 M p o hb hblk, fun v => ?_⟩
  simp only [serWrapTagCode, List.append_assoc] at hblk
  have hBody : BlockAt p (o + 9) (S0.code (o + 9)) := ExprCompile.blockAt_cast _ hblk.right.left rfl
  have hEpi : BlockAt p (o + 9 + S0.len) serWrapEpi :=
    ExprCompile.blockAt_cast _ hblk.right.right (by simp [serWrapTagPro, S0.code_length])
  obtain ⟨_, hSB⟩ := S0.ok (spec := spec) M p (o + 9) hb v hBody
  exact bpt_pro_body_epi (serWrapTagPro w tag) serWrapEpi (lP := 9) (lB := S0.len) (lE := 2)
    rfl rfl (by omega) hblk.left rfl hEpi rfl
    (BlockPostTouched.of_detB hSB (hS0.2 (spec := spec) M p (o + 9) hb v hBody))
    (fun c _ ⟨hR, _, hF⟩ => by
      obtain ⟨hm, h1', h0', hwr, hR', hsb, -, hC, hhp, -, -, -, -⟩ := serWrapTagPro_exec w tag c
      have hmul : 1 + S0.words v ≤ (1 + S0.words v) * w := Nat.le_mul_of_pos_right _ hw
      have hrC : rC = regC := rfl
      refine ⟨by simp +decide [serWrapTagPro, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, serWrapTagTime],
        ⟨h1', h0', hwr, by rw [hhp, hsb], by rw [hsb, hS0.1, hrC, hC]; omega,
          by rw [hm, hhp, hR']
             exact Prims.Repr_stable w sEnc (fun x _ _ => Function.update_of_ne (by omega) tag c.data.mem) t v _ hR,
          by rw [hrC, hC]; exact Phase.fits_mono (by dsimp only [serWrapTagTime]; omega) hF⟩,
        by rw [hrC, hC]; dsimp only [serWrapTagTime]; omega⟩)
    (fun _ _ _ _ _ => by simp [serWrapEpi, InstrsTouchedBelow, InstrTouchedBelow])

/-- **`DesIPT` → `DesFOKT`.** -/
theorem DesIPT.toDesFOKT {w : Nat} {t : Ty S} {P : t.denote → Prop} {D0 : DesIP w t P}
    (hD0 : DesIPT D0) (M : RAMMacros) (p : RAMProgram numRegs) (o hb : Nat)
    (hblk : BlockAt p o (desWrapCode w D0.code o))
    (tD : Nat → Nat) (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v → P v ∧ ValFitsW w sEnc t v ∧ t.LooseWordEnc w v (packBits w bs) ∧
      D0.alloc v + 3 ≤ tD bs.length ∧ D0.time v + 7 ≤ tD bs.length) :
    DesFOKT (spec := spec) w M sEnc p o (D0.len + 7) hb regC regT regX DesKeep t tD In := by
  refine ⟨D0.toDesFOK M p o hb hblk tD In hIn, fun bs v hin => ?_⟩
  obtain ⟨hPv, hvf, hl, halloc, _⟩ := hIn bs v hin
  simp only [desWrapCode, List.append_assoc] at hblk
  have hBody : BlockAt p (o + 6) (D0.code (o + 6)) := ExprCompile.blockAt_cast _ hblk.right.left rfl
  have hEpi : BlockAt p (o + 6 + D0.len) desWrapEpi :=
    ExprCompile.blockAt_cast _ hblk.right.right (by simp [desWrapPro, D0.code_length])
  obtain ⟨_, hDB⟩ := D0.ok (spec := spec) M p (o + 6) v (packBits w bs) hPv hvf hl hBody
  exact bpt_pro_body_epi (desWrapPro w) desWrapEpi (lP := 6) (lB := D0.len) (lE := 1)
    rfl rfl (by omega) hblk.left rfl hEpi rfl
    (BlockPostTouched.of_detB hDB (hD0 (spec := spec) M p (o + 6) v (packBits w bs) hPv hvf hl hBody))
    (fun c _ ⟨_, hW, hbelow, _, _, hF⟩ => by
      obtain ⟨hm, h1', h0', hwr, hsb, hR', hhp, -, -, -, -, -⟩ := desWrapPro_exec w c
      refine ⟨by simp [desWrapPro, InstrsTouchedBelow, InstrTouchedBelow],
        ⟨h1', h0', hwr, by rw [hR', hhp]; omega, by rw [hsb, hhp]; omega,
          Or.inr (by rw [hsb, hR']; exact hbelow), fun i hi => by rw [hm, hsb]; exact hW i hi,
          by rw [hhp]; exact Phase.fits_mono (by omega) hF⟩, by rw [hhp]; omega⟩)
    (fun c _ _ _ ⟨hhp2, hrR2, _⟩ => by
      obtain ⟨_, _, _, _, _, hR1, hhp1, _, _, _, _, _⟩ := desWrapPro_exec w c
      simp [desWrapEpi, InstrsTouchedBelow, InstrTouchedBelow, hrR2, hR1]; omega)

/-- **`DesIT` → `DesFOKT`.** -/
theorem DesIT.toDesFOKT {w : Nat} {t : Ty S} {D0 : DesI w t} (hD0 : DesIT D0)
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb : Nat)
    (hblk : BlockAt p o (desWrapCode w D0.code o))
    (tD : Nat → Nat) (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v → ValFitsW w sEnc t v ∧ t.LooseWordEnc w v (packBits w bs) ∧
      D0.alloc v + 3 ≤ tD bs.length ∧ D0.time v + 7 ≤ tD bs.length) :
    DesFOKT (spec := spec) w M sEnc p o (D0.len + 7) hb regC regT regX DesKeep t tD In :=
  DesIPT.toDesFOKT (DesIT.toDesIPT hD0) M p o hb hblk tD In (fun bs v h => ⟨trivial, hIn bs v h⟩)

/-- **`desValFlat` → `DesFOKT` with monotone time `desValFlatTD t`.** -/
theorem desValFlat_toDesFOKT {w : Nat} (hw : 0 < w) {t : Ty S} (hno : t.NoTbl)
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb : Nat)
    (hblk : BlockAt p o (desWrapCode w (fun o' => desCode t o' [] false) o)) :
    DesFOKT (spec := spec) w M sEnc p o (desSz t [] false + 7) hb regC regT regX DesKeep t
      (desValFlatTD t) (DesValFlatIn w t) := by
  refine DesIPT.toDesFOKT (desValFlat_BT hw t) M p o hb hblk (desValFlatTD t) (DesValFlatIn w t) ?_
  rintro bs v ⟨rfl, hvf, hvflat⟩
  have hmax : max w 1 = w := Nat.max_eq_left hw
  have hwfit : t.WFits (max w 1) v := by
    rw [hmax]; exact DslWordCodecProofs.wFits_of_valFitsW hw t v hvf
  have hpk : packBits w (@BitCodec.encode _ (t.wordCodec w) v) = t.wordEnc w v := by
    simpa [hmax] using DslWordCodecProofs.packBits_encode w t v hwfit
  have hl : t.LooseWordEnc w v (packBits w (@BitCodec.encode _ (t.wordCodec w) v)) := by
    rw [hpk]; exact DslWordCodecProofs.looseWordEnc_wordEnc hw t hno v
  have helen : (@BitCodec.encode _ (t.wordCodec w) v).length = (t.wordEnc w v).length * w := by
    simpa [hmax] using DslWordCodecProofs.encode_length w t v
  have hwe : (t.wordEnc w v).length ≤ (@BitCodec.encode _ (t.wordCodec w) v).length := by
    rw [helen]; exact Nat.le_mul_of_pos_right _ hw
  have halloc := QueryCodec.desAlloc_le_wordEnc hw t v
  have htime := MacroWord.DesComp.desTime_le w t v [] false
  simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at htime
  have hmul : tyNodes t * (2 * tyNodes t + 14) + 14 * tyNodes t =
      tyNodes t * (2 * tyNodes t + 28) := by ring
  refine ⟨hvflat, hvf, hl, ?_, ?_⟩ <;> (dsimp only [desValFlat, desValFlatTD]; omega)

/-- **`DesIPT` → `DesOKT` (phase deserializer wrapper).** -/
theorem DesIPT.toDesOKT {w : Nat} {t : Ty S} {P : t.denote → Prop} {D0 : DesIP w t P}
    (hD0 : DesIPT D0) (M : RAMMacros) (p : RAMProgram numRegs) (o HB tD : Nat)
    (hblk : BlockAt p o (desPhaseWrap w D0.code o))
    (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v → P v ∧ ValFitsW w sEnc t v ∧ t.LooseWordEnc w v (packBits w bs) ∧
      D0.alloc v + 3 ≤ tD ∧ D0.time v + 7 ≤ tD) :
    DesOKT (spec := spec) w M sEnc p o (D0.len + 7) HB tD t In := by
  refine ⟨MacroWordCodecIface.DesIP.toDesOK D0 M p o HB tD hblk In hIn, fun bs v hin => ?_⟩
  obtain ⟨hPv, hvf, hl, halloc, _⟩ := hIn bs v hin
  simp only [desPhaseWrap, List.append_assoc] at hblk
  have hBody : BlockAt p (o + 6) (D0.code (o + 6)) := ExprCompile.blockAt_cast _ hblk.right.left rfl
  have hEpi : BlockAt p (o + 6 + D0.len) desWrapEpi :=
    ExprCompile.blockAt_cast _ hblk.right.right (by simp [desPhasePro, D0.code_length])
  obtain ⟨_, hDB⟩ := D0.ok (spec := spec) M p (o + 6) v (packBits w bs) hPv hvf hl hBody
  exact bpt_pro_body_epi (desPhasePro w) desWrapEpi (lP := 6) (lB := D0.len) (lE := 1)
    rfl rfl (by omega) hblk.left rfl hEpi rfl
    (BlockPostTouched.of_detB hDB (hD0 (spec := spec) M p (o + 6) v (packBits w bs) hPv hvf hl hBody))
    (fun c _ ⟨hmem, hlenHB, _, hHBhp, hF⟩ => by
      obtain ⟨hm, h1', h0', hwr, hsb, hR', hhp, -, -, -⟩ := desPhasePro_exec w c
      refine ⟨by simp [desPhasePro, InstrsTouchedBelow, InstrTouchedBelow],
        ⟨h1', h0', hwr, by rw [hR', hhp]; omega, by rw [hsb, hhp]; omega,
          Or.inr (by rw [hsb, hR']; omega),
          fun i hi => by
            rw [hm, hsb, Nat.add_comm 1 i, hmem (i + 1) (by omega)]
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi],
          by rw [hhp]; exact Phase.fits_mono (by omega) hF⟩, by rw [hhp]; omega⟩)
    (fun c _ _ _ ⟨hhp2, hrR2, _⟩ => by
      obtain ⟨_, _, _, _, _, hR1, hhp1, _, _, _⟩ := desPhasePro_exec w c
      simp [desWrapEpi, InstrsTouchedBelow, InstrTouchedBelow, hrR2, hR1]; omega)

/-- **`DesIT` → `DesOKT` (phase deserializer wrapper).** -/
theorem DesIT.toDesOKT {w : Nat} {t : Ty S} {D0 : DesI w t} (hD0 : DesIT D0)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB tD : Nat)
    (hblk : BlockAt p o (desPhaseWrap w D0.code o))
    (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v → ValFitsW w sEnc t v ∧ t.LooseWordEnc w v (packBits w bs) ∧
      D0.alloc v + 3 ≤ tD ∧ D0.time v + 7 ≤ tD) :
    DesOKT (spec := spec) w M sEnc p o (D0.len + 7) HB tD t In :=
  DesIPT.toDesOKT (DesIT.toDesIPT hD0) M p o HB tD hblk In (fun bs v h => ⟨trivial, hIn bs v h⟩)

/-- **`SerIT` → `SerOKPT` (phase serializer wrapper).** -/
theorem SerIT.toSerOKPT {w : Nat} (hw : 0 < w) {t : Ty S} {S0 : SerI w t} (hS0 : SerIT S0)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax tS : Nat)
    (hblk : BlockAt p o (serPhaseWrap w S0.code o))
    (P : t.denote → Prop) (tS0 hw0 : Nat) (hcap : tS0 + hw0 ≤ tS)
    (hbound : ∀ v c, P v → Phase.SerPre w sEnc HB Hmax tS t v c →
      S0.words v ≤ hw0 ∧ S0.time v + 5 ≤ tS0) :
    SerOKPT (spec := spec) w M sEnc p o (S0.len + 5) HB Hmax tS t P
      (fun bs v => OutWord w t bs v ∧ ValFitsW w sEnc t v) := by
  refine ⟨MacroWordCodecIface.SerI.toSerOKP hw S0 hS0.1 M p o HB Hmax tS hblk P tS0 hw0 hcap
    hbound, fun v hP => ?_⟩
  simp only [serPhaseWrap] at hblk
  have hBody : BlockAt p (o + 5) (S0.code (o + 5)) := ExprCompile.blockAt_cast _ hblk.right rfl
  obtain ⟨_, hSB⟩ := S0.ok (spec := spec) M p (o + 5) HB v hBody
  exact bpt_pro_body_epi (serPhasePro w) [] (lP := 5) (lB := S0.len) (lE := 0)
    rfl rfl (by omega) hblk.left rfl (fun _ hi => absurd hi (by simp)) rfl
    (BlockPostTouched.of_detB hSB (hS0.2 (spec := spec) M p (o + 5) HB v hBody))
    (fun c _ hc => by
      obtain ⟨hwords, _⟩ := hbound v c hP hc
      obtain ⟨hR, hcur, _, _, hF⟩ := hc
      obtain ⟨hm, h1', h0', hwr, hR', hsb, hC, hhp, -, -, -⟩ := serPhasePro_exec w c
      have hrC : rC = regC := rfl
      refine ⟨by simp [serPhasePro, InstrsTouchedBelow, InstrTouchedBelow],
        ⟨h1', h0', hwr, by rw [hhp, hsb], by rw [hsb, hS0.1, hrC, hC, hcur]; omega,
          by rw [hm, hhp, hR']; exact hR,
          by rw [hrC, hC, hcur]; exact Phase.fits_mono (by omega) hF⟩,
        by rw [hrC, hC, hcur]; omega⟩)
    (fun _ _ _ _ _ => trivial)

end MacroWordWrappers

/-! ### `shift1Code`, `serHalt`, and `serShift1Halt` touched bounds (`CompileCodec2PW`) -/

section Shift1

private theorem shift1Code_blockTouched {w : Nat} (_hw : 0 < w) {M : RAMMacros}
    {p : RAMProgram numRegs} (o o' Kw : Nat) (ho : o' = o) (hb : BlockAt p o (shift1Code w o')) :
    BlockTouched (spec := spec) w M p o 21
      (fun c => ∃ q, Shift1PreV w Kw q c)
      (fun c => c.data.regs regHp + Kw) := by
  subst o'
  have h0 : BlockAt p o ([RAMInstr.branch (.eq regHp regC) (o + 21)] ++
      (shift1Prologue w ++ (shift1Loop (o + 9) ++ [.store sR2 regT]))) := by
    simpa [shift1Code, List.append_assoc] using hb
  have hbr : p[o]? = some (.branch (.eq regHp regC) (o + 21)) := h0.left.singleton
  have h1 := blockAt_cons_right h0 (o' := o + 1) (by simp)
  have h2 := blockAt_cons_right h1 (o' := o + 9) (by simp)
  have h3 := blockAt_cons_right h2 (o' := o + 20) (by simp)
  obtain ⟨hbrL, hbodyL, hjL⟩ := blockAt_while_parts h2.left
  intro T c c' ⟨hpc, ⟨m0, ws⟩, hq⟩ hc'
  set B₀ := c.data.regs regHp + Kw
  have hR : InR o (o + 21) c.pc := by simp only [InR]; omega
  obtain ⟨-, -, hstep⟩ := runIn_branch_inv hR (hpc ▸ hbr) hc'
  rw [hpc] at hstep
  cases hq_br : condHolds c (.eq regHp regC)
  · simp only [hq_br, Bool.false_eq_true, ite_false] at hstep
    have hlt_hpC : c.data.regs regHp < c.data.regs regC := by
      have hC := hq.2.2.1; simp only [condHolds, decide_eq_false_iff_not] at hq_br; omega
    have hC_le : c.data.regs regC ≤ B₀ := by have := hq.1; have := hq.2.2.1; omega
    let Inv : RAMCfg numRegs → Prop := fun s =>
      s.data.regs sR2 < s.data.regs regX ∧ s.data.regs regX ≤ s.data.regs regC ∧
      s.data.regs regC ≤ B₀ ∧ s.data.regs sR7 = 1
    have hPro := simple_blockPostTouched (spec := spec) (w := w) (M := M) (shift1Prologue w) h1.left rfl
      (Pre := fun s => s.data.regs regHp < s.data.regs regC ∧ s.data.regs regC ≤ B₀)
      (Post := fun _ s' => Inv s') (B := fun _ => B₀)
      (fun s _ ⟨hlt, hle⟩ _ => by
        obtain ⟨_, _, eC, _, _, eR2, eX, _, e7, _, _, _, _⟩ := shift1Prologue_exec w s
        exact ⟨⟨by rw [eR2, eX]; omega, by rw [eX, eC]; omega, by rw [eC]; exact hle, e7⟩,
          by simp +decide [shift1Prologue, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs]; omega⟩)
    have hBody := simple_blockPostTouched (spec := spec) (w := w) (M := M) shift1Body hbodyL rfl
      (Pre := fun s => Inv s ∧ condHolds s (.eq regX regC) = false)
      (Post := fun _ s' => Inv s') (B := fun _ => B₀)
      (fun s _ ⟨⟨h2X, hXC, hCB, h7⟩, hf⟩ _ => by
        have hlt : s.data.regs regX < s.data.regs regC := by
          simp only [condHolds, decide_eq_false_iff_not] at hf; omega
        exact ⟨by simp +decide [Inv, shift1Body, exec, set_regs, RAMBinOp.eval, h7]; omega,
          by simp +decide [shift1Body, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs]; omega⟩)
    have hLoop := (BlockPostTouched.loop (.eq regX regC) Inv hbrL hjL (fun _ _ h => h) hBody).len_eq rfl
    have hEnd := simple_blockPostTouched (spec := spec) (w := w) (M := M) [.store sR2 regT] h3 rfl
      (Pre := fun s => Inv s) (Post := fun _ _ => True) (B := fun _ => B₀)
      (fun s _ ⟨h2X, hXC, hCB, _⟩ _ => ⟨trivial, by simp [InstrsTouchedBelow, InstrTouchedBelow]; omega⟩)
    have h12 := hPro.seqC hLoop (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h.1)
    have h123 := h12.seqC hEnd (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => trivial)
    rw [show o + 21 = (o + 1) + ((8 + 11) + 1) by omega] at hstep
    have hsub := RamLib.Run.runIn_sub (spec := spec) w M p (lo := o) (hi := (o + 1) + ((8 + 11) + 1))
      (a := o + 1) (b := (o + 1) + ((8 + 11) + 1)) T ⟨by omega, by omega⟩ (goto c (o + 1))
    rw [hsub] at hstep
    obtain ⟨c₁, hc₁, hrem⟩ := RamLib.Run.mem_support_obind hstep
    obtain ⟨hpc₁, _, ht⟩ := h123 T (goto c (o + 1)) c₁ rfl ⟨hlt_hpC, hC_le⟩ hc₁
    rw [runIn_out w M p o ((o + 1) + ((8 + 11) + 1)) T c₁
      (by simp only [InR, hpc₁, shift1Prologue, shift1Body, List.length_cons, List.length_nil]; omega)] at hrem
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hrem
    subst hrem
    exact TouchedBelow.goto_left.1 ht
  · simp only [hq_br, ite_true] at hstep
    rw [runIn_out w M p o (o + 21) T _ (by simp only [InR, goto]; omega)] at hstep
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hstep
    subst hstep
    exact TouchedBelow.goto_self B₀ c (o + 21)

/-- **`serPreCode ++ ser ++ serPostCode w` (`serHalt_spec_serOKP`) touches `< c.data.regs regHp + tS`.** -/
theorem serHalt_blockTouched {w : Nat} (_hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (p : RAMProgram numRegs)
    (o lS HB Hmax tS : Nat) (t : Ty S) (P : t.denote → Prop) (Out : List Bool → t.denote → Prop)
    (hpre : BlockAt p o serPreCode)
    (hser : SerOKPT (spec := spec) w M enc p (o + 2) lS HB Hmax tS t P Out)
    (hpost : BlockAt p (o + (2 + lS)) (serPostCode w)) :
    BlockTouched (spec := spec) w M p o (2 + lS + 3)
      (fun c => ∃ v, P v ∧ SerHaltPre w enc HB Hmax tS t v c)
      (fun c => c.data.regs regHp + tS) := by
  obtain ⟨⟨_, _, _, hserS⟩, hserT⟩ := hser
  intro T c c' ⟨hpc, v, hvP, hr, hb, hH, hF, hF2⟩ hc'
  obtain ⟨_, hS0⟩ := hserS v hvP
  have hbt := bpt_pro_body_epi (spec := spec) (w := w) (M := M) (p := p)
    serPreCode (serPostCode w) (lP := 2) (lB := lS) (lE := 3) rfl rfl rfl hpre rfl
    (by simpa [Nat.add_assoc] using hpost) rfl
    (BlockPostTouched.of_blockSpec hS0 (hserT v hvP))
    (Pre := SerHaltPre w enc HB Hmax tS t v) (B := fun s => s.data.regs regHp + tS)
    (fun s _ ⟨hr', hb', hH', hF', _⟩ => by
      obtain ⟨_, e2, e3, _, _, e6, e7⟩ := serPreCode_exec s
      exact ⟨by simp [serPreCode, InstrsTouchedBelow, InstrTouchedBelow],
        ⟨by rw [e3, e6, e7]; exact hr', by rw [e2, e3], by rw [e3]; exact hb', by rw [e3]; exact hH', hF'⟩,
        by rw [e3]⟩)
    (fun _ _ _ _ _ => by simp [serPostCode, InstrsTouchedBelow, InstrTouchedBelow])
  exact hbt T c c' ⟨hpc, hr, hb, hH, hF, hF2⟩ hc'

/-- **`serPreCode ++ ser ++ shift1Code ++ serPostCode w` (`serShift1Halt_spec_serOKPW`) touches
`< c.data.regs regHp + tS`.** -/
theorem serShift1Halt_blockTouched {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (p : RAMProgram numRegs)
    (o lS HB Hmax tS : Nat) (t : Ty S) (P : t.denote → Prop) (Out : List Bool → t.denote → Prop)
    (hpre : BlockAt p o serPreCode)
    (hser : SerOKPT (spec := spec) w M enc p (o + 2) lS HB Hmax tS t P Out)
    (hsh : BlockAt p (o + (2 + lS)) (shift1Code w (o + 2 + lS)))
    (hpost : BlockAt p (o + (2 + lS + 21)) (serPostCode w))
    (Kw : Nat) (hKw : Kw ≤ tS)
    (hK : ∀ v ws, P v → Out ((ws : List Nat).flatMap (wordBits w)) v → ws.length ≤ Kw) :
    BlockTouched (spec := spec) w M p o (2 + lS + 21 + 3)
      (fun c => ∃ v, P v ∧ SerHaltPre w enc HB Hmax tS t v c)
      (fun c => c.data.regs regHp + tS) := by
  obtain ⟨⟨_, _, _, hserS⟩, hserT⟩ := hser
  obtain ⟨_, hSh0⟩ := shift1Code_spec (spec := spec) hw (M := M) (p := p) (o + (2 + lS))
    (o + 2 + lS) Kw (by omega) hsh
  have hSh := BlockPostTouched.of_blockSpec hSh0
    (shift1Code_blockTouched hw (o + (2 + lS)) (o + 2 + lS) Kw (by omega) hsh)
  intro T c c' ⟨hpc, v, hvP, hr, hb, hH, hF, hF2⟩ hc'
  obtain ⟨_, hS0⟩ := hserS v hvP
  have hS := BlockPostTouched.of_blockSpec hS0 (hserT v hvP)
  have hP := simple_blockPostTouched (spec := spec) (w := w) (M := M) (p := p) serPreCode hpre rfl
    (Pre := fun s => s = c) (Post := fun _ s₁ => s₁ = execs serPreCode c)
    (B := fun _ => c.data.regs regHp + tS)
    (fun _ _ _ _ => ⟨by simp_all, by simp [serPreCode, InstrsTouchedBelow, InstrTouchedBelow]⟩)
  have h12 := hP.seq hS (fun _ _ _ => le_rfl)
    (fun s s₁ _ e _ e₁ => by
      subst e; subst e₁
      obtain ⟨_, e2, e3, _, _, e6, e7⟩ := serPreCode_exec s
      exact ⟨⟨by rw [e3, e6, e7]; exact hr, by rw [e2, e3], by rw [e3]; exact hb, by rw [e3]; exact hH, hF⟩,
        by rw [e3]⟩)
    (fun _ _ _ _ _ e₁ hp => e₁ ▸ hp)
  have h123 := h12.seq hSh (fun _ _ _ => le_rfl)
    (fun s c₂ _ e _ ⟨ws, hOw, _, hm, hC, hHp, _⟩ => by
      subst e
      obtain ⟨_, e2, e3, _, _, _, e7⟩ := serPreCode_exec s
      exact ⟨⟨(s.data.mem, ws), hK v ws hvP hOw, by rw [hm, hHp, e2, e3, e7],
        by rw [hC, hHp, e2, e3], by rw [hHp, e3]; exact Phase.fits_mono (by omega) hF⟩,
        by rw [hHp, e3]; omega⟩)
    (fun _ _ _ _ _ _ _ => trivial)
  have hPost := simple_blockPostTouched (spec := spec) (w := w) (M := M) (serPostCode w) hpost rfl
    (Pre := fun _ => True) (Post := fun _ _ => True) (B := fun _ => c.data.regs regHp + tS)
    (fun _ _ _ _ => ⟨trivial, by simp [serPostCode, InstrsTouchedBelow, InstrTouchedBelow]⟩)
  have h1234 := h123.seqC hPost (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
  exact (h1234.toBlockTouched T c c' ⟨hpc, rfl⟩ hc')

end Shift1

end Wrappers

end Computational.Proofs.WordRAM.Compile.Touched.MacroWord
