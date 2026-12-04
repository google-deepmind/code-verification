/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.ExprCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeComp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeReq  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompGen
public import Computational.Proofs.WordRAM.Compile.CompIter  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompLoops  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompFoldM  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompMapM  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompConsumeFirst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.QueryG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Codec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.SpecG  -- proof-setup: allow-public-import

/-!
# Computation-side `ExtCodeC` / `ExtOKC` and code-size assembly (`ExtAssembleC`)

Untrusted. Computation-side counterpart to `ExtAssemble`: assembles the computation-compiler
extension record `ExtCodeC O I` via `CodeSizeCompHoles.mkExtCodeC`, proves its simulation witness
`ExtOKC w M enc A B E EC` (parametric for `26 ≤ B` with `CompMapCfmCode`, and concrete for
`35 ≤ B` / `B = 35` across `RAMWordWindow` (`35 ≤ w ≤ wTop = 192`), `w ≤ wTop ≤ 193`, and legacy
`B = 28` / `w ≤ 154` corollaries), and proves its code-size / frame-window witnesses
`ExtWC N EC`, `ExtLC C EC`, and `ExtRC C EC`:

* `CompGen` (`codeIte`, `codeCaseOpt`, `codeCaseSum`, `codePrim`) discharges `ite`, `caseOpt`,
  `caseSum`, `sample`, and `query` (`genC_ite`, `genC_caseOpt`, `genC_caseSum`, `genC_sample`,
  `genC_query`).
* `QueryG` (`codeQuery`, `queryPrimOK`, `PrimOKC.mono_time`) and `CodeSizeCompHoles.primW_codeQuery`
  provide `QueryTagCode` / `QueryCode.ofTagCode` discharging `QueryOK`, `QueryW`, `QueryL`, and
  `QueryR` per oracle tag.
* `CompIter` (`codeIter`, `genC_iter`) discharges `iter` (`17 ≤ B`).
* `CompLoops` (`codeFindM`, `codeAnyM`, `genC_findM`, `genC_anyM`, `genW_findM`, `genW_anyM`)
  discharges `findM` and `anyM` (`26 ≤ B`).
* `CompFoldM` (`codeFoldM`, `foldMLen`, `foldMReq`, `genC_foldM`, `genW_foldM`) discharges `foldM`
  (`26 ≤ B`).
* `CompMapM` (`codeMapM`, `mapMLen`, `mapMReq`, `genC_mapM`, `genW_mapM`) and `CompConsumeFirst`
  (`codeConsumeFirstM`, `consumeFirstMLen`, `consumeFirstMReq`, `genC_consumeFirstM`,
  `genW_consumeFirstM`) instantiate `concreteCompMapCfmCode` and `concreteExtCodeC` (`35 ≤ B`,
  `15 ≤ N`, `104 ≤ C` for `ExtLC`, `7 ≤ C` for `ExtRC`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.ExtAssembleC

open OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMInstr ramProgramBits packBits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface bits)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regFp Slots compSize wireSpec wireEval
  AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK ExtCode ExtOK loopX)
open Computational.Proofs.WordRAM.Compile.CompCompile (GenOKC ExtCodeC ExtOKC CompXB compileComp
  compLen compReq compileComp_ok)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP GenW ExtW ExtL)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC ExtLC compLen_le_nodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR ExtRC compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (PrimW primW_codeQuery CompListHoles
  CompListW CompListL CompListR mkExtCodeC mkExtCodeC_extWC mkExtCodeC_extLC mkExtCodeC_extRC)
open Computational.Proofs.WordRAM.Compile.CompGen (SampOK QueryOK genC_ite genC_caseOpt genC_caseSum
  genC_sample genC_query)
open Computational.Proofs.WordRAM.Compile.CompIter (genC_iter)
open Computational.Proofs.WordRAM.Compile.CompLoops (codeFindM codeAnyM genC_findM genC_anyM
  genW_findM genW_anyM)
open Computational.Proofs.WordRAM.Compile.CompFoldM (codeFoldM foldMLen foldMReq genC_foldM
  genW_foldM)
open Computational.Proofs.WordRAM.Compile.CompMapM (codeMapM mapMLen mapMReq genC_mapM genW_mapM
  extLC_mapM extRC_mapM)
open Computational.Proofs.WordRAM.Compile.CompConsumeFirst (codeConsumeFirstM consumeFirstMLen
  consumeFirstMReq consumeFirstMLen_le genC_consumeFirstM genW_consumeFirstM)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK)
open Computational.Proofs.WordRAM.Compile.Codec (SerFOK DesFOK)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ codeQuery queryPrimOK PrimOKC.mono_time)

/-- Headline word-width cap (`bf4` `CodeSizeFuel.wTop`). -/
@[expose] def wTop : Nat := 192

/-- Word-width window `35 ≤ w ≤ wTop` (`bf4` `CodeSizeFuel.RAMWordWindow'`). -/
@[expose] def RAMWordWindow' (w : Nat) : Prop := 35 ≤ w ∧ w ≤ wTop

/-! ## 1. Length and window bounds for `findM`, `anyM`, and `foldM` -/

section LoopBounds

/-- `EC.findMLen K ll lp` matching `CompLoops.genC_findM`. -/
@[expose] def findMLen (_K ll lp : Nat) : Nat := ll + lp + 47

/-- `EC.findMReq K rl rp` matching `CompLoops.genC_findM`. -/
@[expose] def findMReq (_K rl rp : Nat) : Nat := max 6 (max (rl + 1) (rp + 5))

/-- `EC.anyMLen K ll lp` matching `CompLoops.genC_anyM`. -/
@[expose] def anyMLen (_K ll lp : Nat) : Nat := ll + lp + 47

/-- `EC.anyMReq K rl rp` matching `CompLoops.genC_anyM`. -/
@[expose] def anyMReq (_K rl rp : Nat) : Nat := max 6 (max (rl + 1) (rp + 5))

theorem findMLen_le {C : Nat} (hC : 47 ≤ C) (K la lb : Nat) :
    findMLen K la lb ≤ la + lb + C := by
  simp only [findMLen]; omega

theorem anyMLen_le {C : Nat} (hC : 47 ≤ C) (K la lb : Nat) :
    anyMLen K la lb ≤ la + lb + C := by
  simp only [anyMLen]; omega

theorem foldMLen_le_cap {C : Nat} (hC : 47 ≤ C) (K la lb lc : Nat) :
    foldMLen K la lb lc ≤ la + lb + lc + C := by
  simp only [foldMLen]; omega

theorem findMReq_le {C : Nat} (hC : 6 ≤ C) (K ra rb : Nat) :
    findMReq K ra rb ≤ ra + rb + C := by
  simp only [findMReq]; omega

theorem anyMReq_le {C : Nat} (hC : 6 ≤ C) (K ra rb : Nat) :
    anyMReq K ra rb ≤ ra + rb + C := by
  simp only [anyMReq]; omega

theorem foldMReq_le {C : Nat} (hC : 6 ≤ C) (K ra rb rc : Nat) :
    foldMReq K ra rb rc ≤ ra + rb + rc + C := by
  simp only [foldMReq]; omega

end LoopBounds

/-! ## 2. Parameter bundle for remaining monadic list loops (`mapM`, `consumeFirstM`) -/

/-- Remaining monadic list-loop hole generators (`mapM` from H16, `consumeFirstM` from H17). -/
structure CompMapCfmCode where
  mapM : Nat → Gen → Nat → Gen → Nat → Gen
  mapMLen : Nat → Nat → Nat → Nat
  mapMReq : Nat → Nat → Nat → Nat
  consumeFirstM : Nat → Gen → Nat → Gen → Nat → Gen → Nat → Gen
  consumeFirstMLen : Nat → Nat → Nat → Nat → Nat
  consumeFirstMReq : Nat → Nat → Nat → Nat → Nat

/-- Simulation hypotheses for `CompMapCfmCode` (`ExtOKC.mapM_ok` and `ExtOKC.consumeFirstM_ok`). -/
structure CompMapCfmOK {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (B : Nat) (mc : CompMapCfmCode) : Prop where
  mapM_ok : ∀ {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (f : Comp O I (t :: Γ) u) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gf : Gen)
    (lf rf : Nat) (Xf : Env (t :: Γ) → Nat),
    GenOK w M enc B gl ll rl Xl l → GenOKC w M enc A B gf lf rf Xf f →
    GenOKC w M enc A B (mc.mapM K gl ll gf lf) (mc.mapMLen K ll lf) (mc.mapMReq K rl rf)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ))) (Comp.mapM K l f)
  consumeFirstM_ok : ∀ {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (p : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t) (gl : Gen) (ll rl : Nat)
    (Xl : Env Γ → Nat) (gp : Gen) (lp rp : Nat) (Xp : Env (t :: Γ) → Nat) (gm : Gen)
    (lm rm : Nat) (Xm : Env (t :: Γ) → Nat),
    GenOK w M enc B gl ll rl Xl l → GenOKC w M enc A B gp lp rp Xp p →
    GenOK w M enc B gm lm rm Xm mk →
    GenOKC w M enc A B (mc.consumeFirstM K gl ll gp lp gm lm) (mc.consumeFirstMLen K ll lp lm)
      (mc.consumeFirstMReq K rl rp rm)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ) + Xm (.cons x ρ)))
      (Comp.consumeFirstM K l p mk)

/-- Wide-bits hypotheses for `CompMapCfmCode`. -/
structure CompMapCfmW (N : Nat) (mc : CompMapCfmCode) : Prop where
  mapM : ∀ (K : Nat) (ga : Gen) (la ra La : Nat) (gb : Gen) (lb rb Lb : Nat),
    GenW N ga la ra La → GenW N gb lb rb Lb →
    GenW N (mc.mapM K ga la gb lb) (mc.mapMLen K la lb) (mc.mapMReq K ra rb)
      (2 * bits K + 2 + La + Lb)
  consumeFirstM : ∀ (K : Nat) (ga : Gen) (la ra La : Nat) (gb : Gen) (lb rb Lb : Nat) (gc : Gen)
    (lc rc Lc : Nat), GenW N ga la ra La → GenW N gb lb rb Lb → GenW N gc lc rc Lc →
    GenW N (mc.consumeFirstM K ga la gb lb gc lc) (mc.consumeFirstMLen K la lb lc)
      (mc.consumeFirstMReq K ra rb rc) (2 * bits K + 2 + La + Lb + Lc)

/-- Per-node code-length hypotheses for `CompMapCfmCode`. -/
structure CompMapCfmL (C : Nat) (mc : CompMapCfmCode) : Prop where
  mapM : ∀ K la lb, mc.mapMLen K la lb ≤ la + lb + C
  consumeFirstM : ∀ K la lb lc, mc.consumeFirstMLen K la lb lc ≤ la + lb + lc + C

/-- Per-node frame-window hypotheses for `CompMapCfmCode`. -/
structure CompMapCfmR (C : Nat) (mc : CompMapCfmCode) : Prop where
  mapM : ∀ K ra rb, mc.mapMReq K ra rb ≤ ra + rb + C
  consumeFirstM : ∀ K ra rb rc, mc.consumeFirstMReq K ra rb rc ≤ ra + rb + rc + C

/-- Assemble `CompListHoles O I` from concrete `CompLoops` (`findM`, `anyM`), concrete `CompFoldM`
(`foldM`), and parameterized `CompMapCfmCode` (`mapM`, `consumeFirstM`). -/
@[expose] def mkCompListHoles {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (mc : CompMapCfmCode) : CompListHoles O I where
  findM := codeFindM
  findMLen := findMLen
  findMReq := findMReq
  anyM := codeAnyM
  anyMLen := anyMLen
  anyMReq := anyMReq
  mapM := mc.mapM
  mapMLen := mc.mapMLen
  mapMReq := mc.mapMReq
  consumeFirstM := mc.consumeFirstM
  consumeFirstMLen := mc.consumeFirstMLen
  consumeFirstMReq := mc.consumeFirstMReq
  foldM := codeFoldM
  foldMLen := foldMLen
  foldMReq := foldMReq

theorem mkCompListW {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {N : Nat} (hN : 15 ≤ N) (mc : CompMapCfmCode) (hmc : CompMapCfmW N mc) :
    CompListW N (mkCompListHoles (O := O) (I := I) mc) where
  findM K ga la ra La gb lb rb Lb hA hB := genW_findM hN K ga la ra La gb lb rb Lb hA hB
  anyM K ga la ra La gb lb rb Lb hA hB := genW_anyM hN K ga la ra La gb lb rb Lb hA hB
  mapM := hmc.mapM
  consumeFirstM := hmc.consumeFirstM
  foldM K ga la ra La gb lb rb Lb gc lc rc Lc hA hB hC :=
    genW_foldM hN K ga la ra La gb lb rb Lb gc lc rc Lc hA hB hC

theorem mkCompListL {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {C : Nat} (hC : 47 ≤ C) (mc : CompMapCfmCode) (hmc : CompMapCfmL C mc) :
    CompListL C (mkCompListHoles (O := O) (I := I) mc) where
  findM K la lb := findMLen_le hC K la lb
  anyM K la lb := anyMLen_le hC K la lb
  mapM := hmc.mapM
  consumeFirstM := hmc.consumeFirstM
  foldM K la lb lc := foldMLen_le_cap hC K la lb lc

theorem mkCompListR {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {C : Nat} (hC : 6 ≤ C) (mc : CompMapCfmCode) (hmc : CompMapCfmR C mc) :
    CompListR C (mkCompListHoles (O := O) (I := I) mc) where
  findM K ra rb := findMReq_le hC K ra rb
  anyM K ra rb := anyMReq_le hC K ra rb
  mapM := hmc.mapM
  consumeFirstM := hmc.consumeFirstM
  foldM K ra rb rc := foldMReq_le hC K ra rb rc

/-! ## 3. Sampler and query primitive bundles (`CompGen` + `QueryG`) -/

/-- Primitive sampler code bundle for `CompGen.codePrim`. -/
structure SampCode {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T) where
  gS : I.smp.Samp → Gen
  lS : I.smp.Samp → Nat
  rS : I.smp.Samp → Nat
  XS : (s : I.smp.Samp) → (I.smp.sDom s).denote → Nat

/-- Simulation hypothesis (`CompGen.SampOK`) for `SampCode`. -/
@[expose] def SampCodeOK {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (B : Nat) (sc : SampCode I) : Prop :=
  SampOK (O := O) w M enc A B sc.gS sc.lS sc.rS sc.XS

/-- Wide-bits (`PrimW N`) hypothesis for `SampCode`. -/
structure SampW {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (N : Nat) (sc : SampCode I) : Prop where
  primW : ∀ s, PrimW N (sc.gS s) (sc.lS s) (sc.rS s)

/-- Per-node code-length hypothesis (`lS s + 6 ≤ C`) for `SampCode`. -/
structure SampL {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (C : Nat) (sc : SampCode I) : Prop where
  len_le : ∀ s, sc.lS s + 6 ≤ C

/-- Per-node frame-window hypothesis (`rS s + 2 ≤ C`) for `SampCode`. -/
structure SampR {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (C : Nat) (sc : SampCode I) : Prop where
  req_le : ∀ s, sc.rS s + 2 ≤ C

/-- Canonical vacuous `SampCode` when `I.smp.Samp` is empty. -/
@[expose] def SampCode.ofEmpty {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    [IsEmpty I.smp.Samp] : SampCode I where
  gS s := isEmptyElim s
  lS s := isEmptyElim s
  rS s := isEmptyElim s
  XS s := isEmptyElim s

/-- Primitive query code bundle for `CompGen.codePrim`. -/
structure QueryCode {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T) where
  gQ : I.Tag → Gen
  lQ : I.Tag → Nat
  rQ : I.Tag → Nat
  XQ : (g : I.Tag) → (I.dom g).denote → Nat

/-- Simulation hypothesis (`CompGen.QueryOK`) for `QueryCode`. -/
@[expose] def QueryCodeOK {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (B : Nat) (qc : QueryCode I) : Prop :=
  QueryOK (O := O) w M enc A B qc.gQ qc.lQ qc.rQ qc.XQ

/-- Wide-bits (`PrimW N`) hypothesis for `QueryCode`. -/
structure QueryW {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (N : Nat) (qc : QueryCode I) : Prop where
  primW : ∀ g, PrimW N (qc.gQ g) (qc.lQ g) (qc.rQ g)

/-- Per-node code-length hypothesis (`lQ g + 6 ≤ C`) for `QueryCode`. -/
structure QueryL {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (C : Nat) (qc : QueryCode I) : Prop where
  len_le : ∀ g, qc.lQ g + 6 ≤ C

/-- Per-node frame-window hypothesis (`rQ g + 2 ≤ C`) for `QueryCode`. -/
structure QueryR {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (C : Nat) (qc : QueryCode I) : Prop where
  req_le : ∀ g, qc.rQ g + 2 ≤ C

/-- Per-tag `QueryG.codeQuery` implementation data: serializer, answer guard, deserializer, static
block lengths, and time-bound functions. -/
structure QueryTagCode {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T) (g : I.Tag) where
  serC : Nat → List (RAMInstr numRegs)
  guardC : Nat → List (RAMInstr numRegs)
  desC : Nat → List (RAMInstr numRegs)
  lS : Nat
  lG : Nat
  lD : Nat
  tS : (I.dom g).denote → Nat
  L : (I.dom g).denote → Nat
  tG : Nat → Nat
  tD : Nat → Nat

/-- Canonical `QueryCode I` built via `QueryG.codeQuery` from per-tag `QueryTagCode`. -/
@[expose] def QueryCode.ofTagCode {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (qi : (g : I.Tag) → QueryTagCode I g) : QueryCode I where
  gQ g := codeQuery (qi g).serC (qi g).guardC (qi g).desC (qi g).lS (qi g).lG
  lQ g := (qi g).lS + (qi g).lG + (qi g).lD + 12
  rQ _ := 1
  XQ g x := 2 * (qi g).tS x + (qi g).L x + (qi g).tG ((qi g).L x) + (qi g).tD ((qi g).L x) + 12

/-- Per-tag simulation hypotheses feeding `QueryG.queryPrimOK`. -/
structure QueryTagOK {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (g : I.Tag) (q : QueryTagCode I g) : Prop where
  hlS : ∀ o, (q.serC o).length = q.lS
  hlG : ∀ o, (q.guardC o).length = q.lG
  hlD : ∀ o, (q.desC o).length = q.lD
  ser_ok : ∃ (KeepS : Fin numRegs → Prop) (OutS : Nat → List Nat → (I.dom g).denote → Prop),
    KeepS regFp ∧
    (∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (q.serC o) →
      SerFOK (spec := wireSpec I) w M enc p o q.lS hb regX regC regQ KeepS (I.dom g) q.tS OutS) ∧
    (∀ n ws x, OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
  dec_ok : ∀ x, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
    (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) = some (⟨g, x⟩, [])
  guard_ok : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (q.guardC o) →
    AGuardOK w M A p o q.lG regQ regC regT q.tG
  des_ok : ∃ (KeepD : Fin numRegs → Prop) (In : List Bool → (I.cod g).denote → Prop),
    KeepD regFp ∧
    (∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (q.desC o) →
      DesFOK (spec := wireSpec I) w M enc p o q.lD hb regC regT regX KeepD (I.cod g) q.tD In) ∧
    (∀ x y, A g x y → ∃ bs, In bs y ∧
      packBits w (BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ r : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range r)) =
        packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ++ packBits w bs ∧
      (BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ r : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range r)).length =
        (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length + bs.length)
  len_le : ∀ x y, A g x y → (BitCodec.encode
      (⟨⟨g, x⟩, y⟩ : Σ r : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range r)).length ≤ q.L x
  mono_tG : Monotone q.tG
  mono_tD : Monotone q.tD

/-- Bounded-offset `SmallP N` hypotheses on `QueryTagCode` feeding `primW_codeQuery`. -/
structure QueryTagSmall {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {g : I.Tag} (N : Nat) (q : QueryTagCode I g) : Prop where
  ser_small : ∀ o, o + q.lS ≤ N → (q.serC o).length = q.lS ∧ SmallP N (q.serC o)
  guard_small : ∀ o, o + q.lG ≤ N → (q.guardC o).length = q.lG ∧ SmallP N (q.guardC o)
  des_small : ∀ o, o + q.lD ≤ N → (q.desC o).length = q.lD ∧ SmallP N (q.desC o)

theorem queryR_ofTagCode {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {C : Nat} (qi : (g : I.Tag) → QueryTagCode I g) (hC : 3 ≤ C) :
    QueryR C (QueryCode.ofTagCode qi) :=
  ⟨fun _ => by simp only [QueryCode.ofTagCode]; omega⟩

/-! ## 4. Assembled `ExtCodeC`, `ExtOKC` (`26 ≤ B`, `B = 28`, `B = 35`), and `ExtWC` / `ExtLC` / `ExtRC` -/

section Assemble

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Assemble `ExtCodeC O I` via `CodeSizeCompHoles.mkExtCodeC` from `SampCode`, `QueryCode`,
concrete `CompGen`/`CompIter`/`CompLoops`/`CompFoldM`, and parameterized `CompMapCfmCode`. -/
@[expose] def asmExtCodeC (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode) : ExtCodeC O I :=
  mkExtCodeC sc.gS sc.lS sc.rS sc.XS qc.gQ qc.lQ qc.rQ qc.XQ (mkCompListHoles mc)

/-- Assemble `ExtCodeC O I` with `QueryG.codeQuery`-backed queries (`QueryTagCode`). -/
@[expose] def extCodeC (sc : SampCode I) (qi : (g : I.Tag) → QueryTagCode I g) (mc : CompMapCfmCode) :
    ExtCodeC O I :=
  asmExtCodeC sc (QueryCode.ofTagCode qi) mc

/-- Full `ExtOKC` for `asmExtCodeC sc qc mc` at any multiplier `26 ≤ B`. -/
theorem asmExtOKC
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {E : ExtCode O} (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (hB : 26 ≤ B) (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqc : QueryCodeOK (O := O) w M enc A B qc)
    (hmc : CompMapCfmOK (O := O) w M enc A B mc) :
    ExtOKC w M enc A B E (asmExtCodeC sc qc mc) where
  ite_ok b c d _ _ _ _ _ _ _ _ _ _ _ _ hb ihc ihd := genC_ite b c d hb ihc ihd (by omega)
  caseOpt_ok e n s _ _ _ _ _ _ _ _ _ _ _ _ he ihn ihs :=
    genC_caseOpt e n s he ihn ihs (by omega)
  caseSum_ok e l r _ _ _ _ _ _ _ _ _ _ _ _ he ihl ihr :=
    genC_caseSum e l r he ihl ihr (by omega)
  sample_ok s e _ _ _ _ he := genC_sample s e hsc he
  query_ok g e _ _ _ _ he := genC_query g e hqc he
  iter_ok n e body _ _ _ _ _ _ _ _ Y he ihb hY := genC_iter n e body Y he ihb hY (by omega)
  findM_ok K l p _ _ _ _ _ _ _ _ hl ihp := genC_findM K l p hl ihp hB
  anyM_ok K l p _ _ _ _ _ _ _ _ hl ihp := genC_anyM K l p hl ihp hB
  mapM_ok := hmc.mapM_ok
  consumeFirstM_ok := hmc.consumeFirstM_ok
  foldM_ok K l z f _ _ _ _ _ _ _ _ _ _ _ _ Y hl hz ihf hY :=
    genC_foldM K l z f Y hl hz ihf hY hB

/-- `ExtWC N` for `asmExtCodeC sc qc mc` (`15 ≤ N`). -/
theorem asmExtWC {N : Nat} (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (hN : 15 ≤ N) (hsc : SampW N sc) (hqc : QueryW N qc) (hmc : CompMapCfmW N mc) :
    ExtWC N (asmExtCodeC (O := O) sc qc mc) :=
  mkExtCodeC_extWC hN hsc.primW hqc.primW (mkCompListW hN mc hmc)

/-- `ExtLC C` for `asmExtCodeC sc qc mc` (`47 ≤ C`, hence any `52 ≤ C`). -/
theorem asmExtLC {C : Nat} (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (hC : 47 ≤ C) (hsc : SampL C sc) (hqc : QueryL C qc) (hmc : CompMapCfmL C mc) :
    ExtLC C (asmExtCodeC (O := O) sc qc mc) :=
  mkExtCodeC_extLC (by omega) hsc.len_le hqc.len_le (mkCompListL hC mc hmc)

/-- `ExtRC C` for `asmExtCodeC sc qc mc` (`6 ≤ C`). -/
theorem asmExtRC {C : Nat} (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (hC : 6 ≤ C) (hsc : SampR C sc) (hqc : QueryR C qc) (hmc : CompMapCfmR C mc) :
    ExtRC C (asmExtCodeC (O := O) sc qc mc) :=
  mkExtCodeC_extRC (by omega) hsc.req_le hqc.req_le (mkCompListR hC mc hmc)

/-- `ExtRC C` for `extCodeC sc qi mc` (`6 ≤ C`; `.query` needs no extra hypothesis since
`rQ g = 1` gives `1 + 2 ≤ C`). -/
theorem extCodeC_extRC {C : Nat} (sc : SampCode I) (qi : (g : I.Tag) → QueryTagCode I g)
    (mc : CompMapCfmCode) (hC : 6 ≤ C) (hsc : SampR C sc) (hmc : CompMapCfmR C mc) :
    ExtRC C (extCodeC (O := O) sc qi mc) :=
  asmExtRC sc (QueryCode.ofTagCode qi) mc hC hsc (queryR_ofTagCode qi (by omega)) hmc

end Assemble

/-! ## 5. Concrete `CompMapM` + `CompConsumeFirst` assembly (`35 ≤ B` / `B = 35`) -/

section ConcreteMapCfm

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Frame-window bound for `consumeFirstMReq` (`7 ≤ C`). -/
theorem consumeFirstMReq_le {C : Nat} (hC : 7 ≤ C) (K ra rb rc : Nat) :
    consumeFirstMReq K ra rb rc ≤ ra + rb + rc + C := by
  simp only [consumeFirstMReq]; omega

/-- Concrete `CompMapCfmCode` instantiated from `CompMapM` (`codeMapM`, `mapMLen`, `mapMReq`) and
`CompConsumeFirst` (`codeConsumeFirstM`, `consumeFirstMLen`, `consumeFirstMReq`). -/
@[expose] def concreteCompMapCfmCode : CompMapCfmCode where
  mapM := codeMapM
  mapMLen := mapMLen
  mapMReq := mapMReq
  consumeFirstM := codeConsumeFirstM
  consumeFirstMLen := consumeFirstMLen
  consumeFirstMReq := consumeFirstMReq

/-- `CompMapCfmOK` for `concreteCompMapCfmCode` at any multiplier `35 ≤ B` (both `CompMapM` and
`CompConsumeFirst` close at `35 ≤ B`). -/
theorem concreteCompMapCfmCode_ok
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    (hB : 35 ≤ B) :
    CompMapCfmOK (O := O) w M enc A B concreteCompMapCfmCode where
  mapM_ok K l f _ _ _ _ _ _ _ _ hl hf := genC_mapM K l f hl hf hB
  consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ hl hp hm :=
    genC_consumeFirstM K l p mk hl hp hm hB

/-- `CompMapCfmW N` for `concreteCompMapCfmCode` (`15 ≤ N`; independent of `w`). -/
theorem concreteCompMapCfmCode_W {N : Nat} (hN : 15 ≤ N) :
    CompMapCfmW N concreteCompMapCfmCode where
  mapM K ga la ra La gb lb rb Lb hA hB := genW_mapM hN K ga la ra La gb lb rb Lb hA hB
  consumeFirstM K ga la ra La gb lb rb Lb gc lc rc Lc hA hB hC :=
    genW_consumeFirstM hN K ga la ra La gb lb rb Lb gc lc rc Lc hA hB hC

/-- `CompMapCfmL C` for `concreteCompMapCfmCode` (`104 ≤ C`, since `mapMLen = ll + lf + 52` and
`consumeFirstMLen = ll + lp + lm + 104`). -/
theorem concreteCompMapCfmCode_L {C : Nat} (hC : 104 ≤ C) :
    CompMapCfmL C concreteCompMapCfmCode where
  mapM K la lb := extLC_mapM (by omega) K la lb
  consumeFirstM K la lb lc := consumeFirstMLen_le hC K la lb lc

/-- `CompMapCfmR C` for `concreteCompMapCfmCode` (`7 ≤ C`, since `mapMReq = max rl (rf + 4)` and
`consumeFirstMReq = max 7 (max (rl + 1) (max (rp + 6) (rm + 6)))`). -/
theorem concreteCompMapCfmCode_R {C : Nat} (hC : 7 ≤ C) :
    CompMapCfmR C concreteCompMapCfmCode where
  mapM K ra rb := extRC_mapM (by omega) K ra rb
  consumeFirstM K ra rb rc := consumeFirstMReq_le hC K ra rb rc

/-- **Concrete `ExtCodeC O I` with zero list-loop hole parameters:** assembles `CompGen`,
`CompIter`, `CompLoops`, `CompFoldM`, `CompMapM`, and `CompConsumeFirst` over `sc : SampCode I` and
`qc : QueryCode I`. -/
@[expose] def concreteExtCodeC (sc : SampCode I) (qc : QueryCode I) : ExtCodeC O I :=
  asmExtCodeC sc qc concreteCompMapCfmCode

/-- **Concrete `ExtCodeC O I` over `QueryG.codeQuery` per-tag `QueryTagCode`:** equals
`concreteExtCodeC sc (QueryCode.ofTagCode qi)` definitionally. -/
@[expose] def concreteTagExtCodeC (sc : SampCode I) (qi : (g : I.Tag) → QueryTagCode I g) : ExtCodeC O I :=
  extCodeC sc qi concreteCompMapCfmCode

/-- `ExtWC N` for `concreteExtCodeC sc qc` (`15 ≤ N`). -/
theorem concreteExtCodeC_extWC {N : Nat} (sc : SampCode I) (qc : QueryCode I)
    (hN : 15 ≤ N) (hsc : SampW N sc) (hqc : QueryW N qc) :
    ExtWC N (concreteExtCodeC (O := O) sc qc) :=
  asmExtWC sc qc concreteCompMapCfmCode hN hsc hqc (concreteCompMapCfmCode_W hN)

/-- `ExtLC C` for `concreteExtCodeC sc qc` (`104 ≤ C`). -/
theorem concreteExtCodeC_extLC {C : Nat} (sc : SampCode I) (qc : QueryCode I)
    (hC : 104 ≤ C) (hsc : SampL C sc) (hqc : QueryL C qc) :
    ExtLC C (concreteExtCodeC (O := O) sc qc) :=
  asmExtLC sc qc concreteCompMapCfmCode (by omega) hsc hqc (concreteCompMapCfmCode_L hC)

/-- `ExtRC C` for `concreteExtCodeC sc qc` (`7 ≤ C`). -/
theorem concreteExtCodeC_extRC {C : Nat} (sc : SampCode I) (qc : QueryCode I)
    (hC : 7 ≤ C) (hsc : SampR C sc) (hqc : QueryR C qc) :
    ExtRC C (concreteExtCodeC (O := O) sc qc) :=
  asmExtRC sc qc concreteCompMapCfmCode (by omega) hsc hqc (concreteCompMapCfmCode_R hC)

/-- `ExtRC C` for `concreteTagExtCodeC sc qi` (`7 ≤ C`). -/
theorem concreteTagExtCodeC_extRC {C : Nat} (sc : SampCode I) (qi : (g : I.Tag) → QueryTagCode I g)
    (hC : 7 ≤ C) (hsc : SampR C sc) :
    ExtRC C (concreteTagExtCodeC (O := O) sc qi) :=
  extCodeC_extRC sc qi concreteCompMapCfmCode (by omega) hsc (concreteCompMapCfmCode_R hC)

/-- Frame-window bound `compReq E (concreteExtCodeC sc qc) cm ≤ C * compNodes cm` (`7 ≤ C`). -/
theorem compReq_concreteExtCodeC_le_nodes {C : Nat} (E : ExtCode O) (sc : SampCode I)
    (qc : QueryCode I) (hC : 7 ≤ C) (hER : ExtR C E) (hsc : SampR C sc) (hqc : QueryR C qc)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    compReq E (concreteExtCodeC sc qc) cm ≤ C * compNodes cm :=
  compReq_le_nodes E (concreteExtCodeC sc qc) (by omega) hER
    (concreteExtCodeC_extRC sc qc hC hsc hqc) cm

end ConcreteMapCfm

end Computational.Proofs.WordRAM.Compile.ExtAssembleC
