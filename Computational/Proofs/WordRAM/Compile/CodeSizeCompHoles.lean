/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeComp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeReq  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompGen
public import Computational.Proofs.WordRAM.Compile.CompIter  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.QueryG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.LenGuard  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompListLoop  -- proof-setup: allow-public-import

/-!
# Concrete computation-hole code-size / window instances (`ExtWC`, `ExtLC`, `ExtRC`)

Untrusted. Discharges the code-size (`ExtWC`, `ExtLC`) and frame-window (`ExtRC`) invariants for
the computation-hole generators:

* §1 `PrimW` and `genW_codePrim`: any `SmallP N` primitive block (`sample` / `query`) wrapped in
  `CompGen.codePrim` satisfies `GenW` with zero extra wide-literal bits, plus `finW_smallP` for
  unary finishers (e.g. `op`).
* §2 `QueryG.codeQuery` and `LenGuard.lenGuardBlk`: `sp_lenGuardBlk` (`B ≤ N`, `o + 5 ≤ N`) and
  `primW_codeQuery` from bounded-offset `SmallP N` serializer, guard, and deserializer blocks.
* §3 `CompIter.codeIter`: `wideSum_iterInit` (`≤ 2 * bits n + 2`), `sp_iterDec`, and
  `genW_codeIter` matching `ExtWC.iter`.
* §4 Per-hole length (`ExtLC`) and window (`ExtRC`) lemmas for `ite`, `caseOpt`, `caseSum`,
  `sample`, `query`, `iter`, plus `mkExtCodeC` assembling `ExtCodeC` together with
  `mkExtCodeC_extWC`, `mkExtCodeC_extLC`, and `mkExtCodeC_extRC` parameterized by the monadic
  list-loop bundle `CompListHoles`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles

open _root_.MainSecurity (RAMInstr)
open _root_.ReductionDsl (Sig Ty Ops Iface bits)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regFp regHp Slots)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum wideSum_append)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen codeIte codeCaseOpt codeCaseSum)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append
  wideSum_of_smallP GenW FinW offs_cons sp_copyFin wideSum_natLit wideSum_branch wideSum_jump
  genW_ite genW_caseOpt genW_caseSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC ExtLC)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtRC)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin copyFin_length r2 r3 r4)
open Computational.Proofs.WordRAM.Compile.Prims (loadSlot storeSlot constR)
open Computational.Proofs.WordRAM.Compile.CompGen (codePrim)
open Computational.Proofs.WordRAM.Compile.CompIter (iterInit iterInit_length iterDec
  iterDec_length codeIter)
open Computational.Proofs.WordRAM.Compile.QueryG (qSeg1 qSeg3 codeQuery regD regQ)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT)
open Computational.Proofs.WordRAM.Compile.LenGuard (lenGuardBlk)
open OracleSpec

/-! ## 1. `SmallP` primitive blocks and `codePrim` -/

/-- A primitive block `g` emits `len` `SmallP N` instructions whenever slots are `≤ N`,
`dst + req ≤ N`, and `o + len ≤ N`. -/
@[expose] def PrimW (N : Nat) (g : Gen) (len req : Nat) : Prop :=
  ∀ (offs : Slots) (dst o : Nat), (∀ k ∈ offs, k ≤ N) → dst + req ≤ N → o + len ≤ N →
    (g offs dst o).length = len ∧ SmallP N (g offs dst o)

/-- `CompGen.codePrim` preserves `GenW` when its primitive block is `PrimW N`. -/
theorem genW_codePrim {N : Nat} (hN : 15 ≤ N) {gE gP : Gen} {lE rE La lP rP : Nat}
    (hE : GenW N gE lE rE La) (hP : PrimW N gP lP rP) :
    GenW N (codePrim gE lE gP) (lE + lP + 6) (max 3 (max (rE + 1) (rP + 2))) La := by
  intro offs dst o ho hd hl
  obtain ⟨h1, h2⟩ := hE offs (dst + 1) o ho (by omega) (by omega)
  obtain ⟨h3, h4⟩ := hP ((dst + 1) :: offs) (dst + 2) (o + lE)
    (offs_cons (by omega) ho) (by omega) (by omega)
  have eP := wideSum_of_smallP hN h4
  have eF := wideSum_of_smallP hN
    (sp_copyFin (N := N) (k := dst + 2) (dst := dst) (by omega) (by omega))
  simp only [codePrim, List.length_append, wideSum_append, eP, eF, copyFin_length]
  exact ⟨by omega, by omega⟩

/-! ## 2. `QueryG.codeQuery` and `LenGuard.lenGuardBlk` -/

theorem headD_zero_le {N : Nat} {offs : Slots} (ho : ∀ k ∈ offs, k ≤ N) :
    offs.headD 0 ≤ N := by
  cases offs with
  | nil => exact Nat.zero_le N
  | cons k _ => exact ho k (by simp)

theorem sp_qSeg1 {N : Nat} {offs : Slots} (ho : ∀ k ∈ offs, k ≤ N) :
    SmallP N (qSeg1 (offs.headD 0)) := by
  have hk := headD_zero_le ho
  simp only [qSeg1, loadSlot, List.cons_append, List.nil_append, SmallP, SmallF, and_true]
  exact hk

theorem sp_qSeg3 {N : Nat} : SmallP N qSeg3 := by
  simp [qSeg3, SmallP, SmallF]

theorem sp_storeSlot_regX {N dst : Nat} (hd : dst ≤ N) :
    SmallP N (storeSlot regX regD dst) := by
  simp only [storeSlot, SmallP, SmallF, and_true]
  exact hd

/-- `QueryG.codeQuery` is `PrimW N` (length `lS + lG + lD + 12`, window `1`) whenever its
serializer, guard, and deserializer blocks have constant lengths and are `SmallP N` at bounded
offsets. -/
theorem primW_codeQuery {N lS lG lD : Nat} {serC guardC desC : Nat → List (RAMInstr numRegs)}
    (hS : ∀ o, o + lS ≤ N → (serC o).length = lS ∧ SmallP N (serC o))
    (hG : ∀ o, o + lG ≤ N → (guardC o).length = lG ∧ SmallP N (guardC o))
    (hD : ∀ o, o + lD ≤ N → (desC o).length = lD ∧ SmallP N (desC o)) :
    PrimW N (codeQuery serC guardC desC lS lG) (lS + lG + lD + 12) 1 := by
  intro offs dst o ho hd hl
  obtain ⟨hlS, hsS⟩ := hS (o + 4) (by omega)
  obtain ⟨hlG, hsG⟩ := hG (o + 4 + lS + 1) (by omega)
  obtain ⟨hlD, hsD⟩ := hD (o + 4 + lS + 1 + lG + 4) (by omega)
  refine ⟨?_, ?_⟩
  · simp only [codeQuery, qSeg1, qSeg3, loadSlot, storeSlot, List.length_append,
      List.length_cons, List.length_nil, hlS, hlG, hlD]
    omega
  · simp only [codeQuery, smallP_append]
    refine ⟨⟨⟨⟨⟨⟨sp_qSeg1 ho, hsS⟩, ?_⟩, hsG⟩, sp_qSeg3⟩, hsD⟩,
      sp_storeSlot_regX (by omega)⟩
    simp [SmallP, SmallF]

/-! ## 3. `CompIter.codeIter` -/

theorem wideSum_iterInit {N n dst : Nat} (hN : 15 ≤ N) (hd : dst + 2 ≤ N) :
    wideSum N (iterInit n dst) ≤ 2 * bits n + 2 := by
  simp only [iterInit, wideSum_append]
  have h1 := wideSum_natLit hN (n := n) (dst := dst + 2) hd
  have h2 : wideSum N (constR r3 0) = 0 :=
    wideSum_of_smallP hN (by simp [constR, SmallP, SmallF])
  omega

theorem sp_iterDec {N dst : Nat} (h1 : 1 ≤ N) (hd : dst + 2 ≤ N) :
    SmallP N (iterDec dst) := by
  simp only [iterDec, loadSlot, storeSlot, constR, List.cons_append, List.nil_append,
    SmallP, SmallF, true_and, and_true]
  omega

/-- `CompIter.codeIter` satisfies `GenW` (`ExtWC.iter`), charging `2 * bits n + 2` for the loop
count `n`. -/
theorem genW_codeIter {N : Nat} (hN : 15 ≤ N) (n : Nat) {ge gb : Gen}
    {le re Le lb rb Lb : Nat} (hE : GenW N ge le re Le) (hB : GenW N gb lb rb Lb) :
    GenW N (codeIter n ge le gb lb) (le + lb + 28) (max 3 (max (re + 1) (rb + 3)))
      (2 * bits n + 2 + Le + Lb) := by
  intro offs dst o ho hd hl
  obtain ⟨h1, h2⟩ := hE offs (dst + 1) o ho (by omega) (by omega)
  obtain ⟨h3, h4⟩ := hB ((dst + 1) :: offs) (dst + 3) (o + (le + 5) + 1)
    (offs_cons (by omega) ho) (by omega) (by omega)
  have eInit := wideSum_iterInit hN (n := n) (dst := dst) (by omega)
  have eBr := wideSum_branch hN (.eq r2 r3) (t := o + (le + 5) + (lb + 15) + 2) (by omega)
  have eCp1 := wideSum_of_smallP hN
    (sp_copyFin (N := N) (k := dst + 3) (dst := dst + 1) (by omega) (by omega))
  have eDec := wideSum_of_smallP hN (sp_iterDec (N := N) (dst := dst) (by omega) (by omega))
  have eJmp := wideSum_jump hN (t := o + (le + 5)) (by omega)
  have eCp2 := wideSum_of_smallP hN
    (sp_copyFin (N := N) (k := dst + 1) (dst := dst) (by omega) (by omega))
  simp only [codeIter, List.length_append, wideSum_append, iterInit_length, copyFin_length,
    iterDec_length, List.length_cons, List.length_nil, eBr, eCp1, eDec, eJmp, eCp2]
  exact ⟨by omega, by omega⟩

/-! ## 4. Length / window bounds and `ExtCodeC` assembly -/

section Assemble

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

theorem lenC_ite {C : Nat} (hC : 6 ≤ C) (la lb lc : Nat) :
    la + 4 + (lc + 2 + lb) ≤ la + lb + lc + C := by omega

theorem lenC_caseOpt {C : Nat} (hC : 21 ≤ C) (la lb lc : Nat) :
    la + 4 + (lb + 2 + (9 + lc + 6)) ≤ la + lb + lc + C := by omega

theorem lenC_caseSum {C : Nat} (hC : 39 ≤ C) (la lb lc : Nat) :
    la + 7 + ((9 + lb + 6) + 2 + (9 + lc + 6)) ≤ la + lb + lc + C := by omega

theorem lenC_prim {C lP : Nat} (hC : lP + 6 ≤ C) (la : Nat) :
    la + lP + 6 ≤ la + C := by omega

theorem lenC_iter {C : Nat} (hC : 28 ≤ C) (la lb : Nat) :
    la + lb + 28 ≤ la + lb + C := by omega

theorem reqC_ite {C : Nat} (hC : 2 ≤ C) (ra rb rc : Nat) :
    max 2 (max (ra + 1) (max rb rc)) ≤ ra + rb + rc + C := by omega

theorem reqC_caseOpt {C : Nat} (hC : 4 ≤ C) (ra rb rc : Nat) :
    max 4 (max (ra + 1) (max rb (rc + 3))) ≤ ra + rb + rc + C := by omega

theorem reqC_caseSum {C : Nat} (hC : 4 ≤ C) (ra rb rc : Nat) :
    max 4 (max (ra + 1) (max (rb + 3) (rc + 3))) ≤ ra + rb + rc + C := by omega

theorem reqC_prim {C rP : Nat} (hC3 : 3 ≤ C) (hCP : rP + 2 ≤ C) (ra : Nat) :
    max 3 (max (ra + 1) (rP + 2)) ≤ ra + C := by omega

theorem reqC_iter {C : Nat} (hC : 3 ≤ C) (ra rb : Nat) :
    max 3 (max (ra + 1) (rb + 3)) ≤ ra + rb + C := by omega

/-- Code, length, and window holes for the 5 monadic list loops (`findM`, `anyM`, `mapM`,
`consumeFirstM`, `foldM`). -/
structure CompListHoles (O : Ops S) (I : Iface S T) where
  findM : Nat → Gen → Nat → Gen → Nat → Gen
  findMLen : Nat → Nat → Nat → Nat
  findMReq : Nat → Nat → Nat → Nat
  anyM : Nat → Gen → Nat → Gen → Nat → Gen
  anyMLen : Nat → Nat → Nat → Nat
  anyMReq : Nat → Nat → Nat → Nat
  mapM : Nat → Gen → Nat → Gen → Nat → Gen
  mapMLen : Nat → Nat → Nat → Nat
  mapMReq : Nat → Nat → Nat → Nat
  consumeFirstM : Nat → Gen → Nat → Gen → Nat → Gen → Nat → Gen
  consumeFirstMLen : Nat → Nat → Nat → Nat → Nat
  consumeFirstMReq : Nat → Nat → Nat → Nat → Nat
  foldM : Nat → Gen → Nat → Gen → Nat → Gen → Nat → Gen
  foldMLen : Nat → Nat → Nat → Nat → Nat
  foldMReq : Nat → Nat → Nat → Nat → Nat

/-- `GenW` hypotheses on `CompListHoles`. -/
structure CompListW (N : Nat) (L : CompListHoles O I) : Prop where
  findM : ∀ (K : Nat) (ga : Gen) (la ra La : Nat) (gb : Gen) (lb rb Lb : Nat),
    GenW N ga la ra La → GenW N gb lb rb Lb →
    GenW N (L.findM K ga la gb lb) (L.findMLen K la lb) (L.findMReq K ra rb)
      (2 * bits K + 2 + La + Lb)
  anyM : ∀ (K : Nat) (ga : Gen) (la ra La : Nat) (gb : Gen) (lb rb Lb : Nat),
    GenW N ga la ra La → GenW N gb lb rb Lb →
    GenW N (L.anyM K ga la gb lb) (L.anyMLen K la lb) (L.anyMReq K ra rb)
      (2 * bits K + 2 + La + Lb)
  mapM : ∀ (K : Nat) (ga : Gen) (la ra La : Nat) (gb : Gen) (lb rb Lb : Nat),
    GenW N ga la ra La → GenW N gb lb rb Lb →
    GenW N (L.mapM K ga la gb lb) (L.mapMLen K la lb) (L.mapMReq K ra rb)
      (2 * bits K + 2 + La + Lb)
  consumeFirstM : ∀ (K : Nat) (ga : Gen) (la ra La : Nat) (gb : Gen) (lb rb Lb : Nat) (gc : Gen)
    (lc rc Lc : Nat), GenW N ga la ra La → GenW N gb lb rb Lb → GenW N gc lc rc Lc →
    GenW N (L.consumeFirstM K ga la gb lb gc lc) (L.consumeFirstMLen K la lb lc)
      (L.consumeFirstMReq K ra rb rc) (2 * bits K + 2 + La + Lb + Lc)
  foldM : ∀ (K : Nat) (ga : Gen) (la ra La : Nat) (gb : Gen) (lb rb Lb : Nat) (gc : Gen)
    (lc rc Lc : Nat), GenW N ga la ra La → GenW N gb lb rb Lb → GenW N gc lc rc Lc →
    GenW N (L.foldM K ga la gb lb gc lc) (L.foldMLen K la lb lc) (L.foldMReq K ra rb rc)
      (2 * bits K + 2 + La + Lb + Lc)

/-- Per-node length cap `C` on `CompListHoles`. -/
structure CompListL (C : Nat) (L : CompListHoles O I) : Prop where
  findM : ∀ K la lb, L.findMLen K la lb ≤ la + lb + C
  anyM : ∀ K la lb, L.anyMLen K la lb ≤ la + lb + C
  mapM : ∀ K la lb, L.mapMLen K la lb ≤ la + lb + C
  consumeFirstM : ∀ K la lb lc, L.consumeFirstMLen K la lb lc ≤ la + lb + lc + C
  foldM : ∀ K la lb lc, L.foldMLen K la lb lc ≤ la + lb + lc + C

/-- Per-node window cap `C` on `CompListHoles`. -/
structure CompListR (C : Nat) (L : CompListHoles O I) : Prop where
  findM : ∀ K ra rb, L.findMReq K ra rb ≤ ra + rb + C
  anyM : ∀ K ra rb, L.anyMReq K ra rb ≤ ra + rb + C
  mapM : ∀ K ra rb, L.mapMReq K ra rb ≤ ra + rb + C
  consumeFirstM : ∀ K ra rb rc, L.consumeFirstMReq K ra rb rc ≤ ra + rb + rc + C
  foldM : ∀ K ra rb rc, L.foldMReq K ra rb rc ≤ ra + rb + rc + C

/-- Assemble `ExtCodeC` from concrete `ite`/`caseOpt`/`caseSum`/`iter` templates, primitive
samplers `(gS, lS, rS, XS)` and queries `(gQ, lQ, rQ, XQ)` via `codePrim`, and list-loop holes `L`.
Matches `CompGen.genC_*` and `CompIter.genC_iter`. -/
@[expose] def mkExtCodeC (gS : I.smp.Samp → Gen) (lS rS : I.smp.Samp → Nat)
    (XS : (s : I.smp.Samp) → (I.smp.sDom s).denote → Nat)
    (gQ : I.Tag → Gen) (lQ rQ : I.Tag → Nat)
    (XQ : (g : I.Tag) → (I.dom g).denote → Nat)
    (L : CompListHoles O I) : ExtCodeC O I where
  ite gb lb gc lc gd ld := codeIte gb gc gd lb lc ld
  iteLen lb lc ld := lb + 4 + (ld + 2 + lc)
  iteReq rb rc rd := max 2 (max (rb + 1) (max rc rd))
  caseOpt ge le gn ln gs ls := codeCaseOpt ge gn gs le ln ls
  caseOptLen le ln ls := le + 4 + (ln + 2 + (9 + ls + 6))
  caseOptReq re rn rs := max 4 (max (re + 1) (max rn (rs + 3)))
  caseSum ge le gl ll gr lr := codeCaseSum ge gl gr le ll lr
  caseSumLen le ll lr := le + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6))
  caseSumReq re rl rr := max 4 (max (re + 1) (max (rl + 3) (rr + 3)))
  sample s ge le := codePrim ge le (gS s)
  sampleLen s le := le + lS s + 6
  sampleReq s re := max 3 (max (re + 1) (rS s + 2))
  query g ge le := codePrim ge le (gQ g)
  queryLen g le := le + lQ g + 6
  queryReq g re := max 3 (max (re + 1) (rQ g + 2))
  iter := codeIter
  iterLen _ le lb := le + lb + 28
  iterReq _ re rb := max 3 (max (re + 1) (rb + 3))
  findM := L.findM
  findMLen := L.findMLen
  findMReq := L.findMReq
  anyM := L.anyM
  anyMLen := L.anyMLen
  anyMReq := L.anyMReq
  mapM := L.mapM
  mapMLen := L.mapMLen
  mapMReq := L.mapMReq
  consumeFirstM := L.consumeFirstM
  consumeFirstMLen := L.consumeFirstMLen
  consumeFirstMReq := L.consumeFirstMReq
  foldM := L.foldM
  foldMLen := L.foldMLen
  foldMReq := L.foldMReq
  sampX s x := XS s x + 6
  queryX g x := XQ g x + 6

/-- **`ExtWC` instance** for `mkExtCodeC`. -/
theorem mkExtCodeC_extWC {N : Nat} (hN : 15 ≤ N)
    {gS : I.smp.Samp → Gen} {lS rS : I.smp.Samp → Nat}
    {XS : (s : I.smp.Samp) → (I.smp.sDom s).denote → Nat}
    {gQ : I.Tag → Gen} {lQ rQ : I.Tag → Nat}
    {XQ : (g : I.Tag) → (I.dom g).denote → Nat}
    {L : CompListHoles O I}
    (hS : ∀ s, PrimW N (gS s) (lS s) (rS s))
    (hQ : ∀ g, PrimW N (gQ g) (lQ g) (rQ g))
    (hL : CompListW N L) :
    ExtWC N (mkExtCodeC gS lS rS XS gQ lQ rQ XQ L) where
  ite _ _ _ _ _ _ _ _ _ _ _ _ hA hB hC := genW_ite hN hA hB hC
  caseOpt _ _ _ _ _ _ _ _ _ _ _ _ hA hB hC := genW_caseOpt hN hA hB hC
  caseSum _ _ _ _ _ _ _ _ _ _ _ _ hA hB hC := genW_caseSum hN hA hB hC
  sample s _ _ _ _ hA := genW_codePrim hN hA (hS s)
  query g _ _ _ _ hA := genW_codePrim hN hA (hQ g)
  iter K _ _ _ _ _ _ _ _ hA hB := genW_codeIter hN K hA hB
  findM := hL.findM
  anyM := hL.anyM
  mapM := hL.mapM
  consumeFirstM := hL.consumeFirstM
  foldM := hL.foldM

/-- **`ExtLC` instance** for `mkExtCodeC` (`39 ≤ C`, satisfied by any `52 ≤ C`). -/
theorem mkExtCodeC_extLC {C : Nat} (hC : 39 ≤ C)
    {gS : I.smp.Samp → Gen} {lS rS : I.smp.Samp → Nat}
    {XS : (s : I.smp.Samp) → (I.smp.sDom s).denote → Nat}
    {gQ : I.Tag → Gen} {lQ rQ : I.Tag → Nat}
    {XQ : (g : I.Tag) → (I.dom g).denote → Nat}
    {L : CompListHoles O I}
    (hS : ∀ s, lS s + 6 ≤ C)
    (hQ : ∀ g, lQ g + 6 ≤ C)
    (hL : CompListL C L) :
    ExtLC C (mkExtCodeC gS lS rS XS gQ lQ rQ XQ L) where
  ite := lenC_ite (by omega)
  caseOpt := lenC_caseOpt (by omega)
  caseSum := lenC_caseSum hC
  sample s := lenC_prim (hS s)
  query g := lenC_prim (hQ g)
  iter _ := lenC_iter (by omega)
  findM := hL.findM
  anyM := hL.anyM
  mapM := hL.mapM
  consumeFirstM := hL.consumeFirstM
  foldM := hL.foldM

/-- **`ExtRC` instance** for `mkExtCodeC` (`4 ≤ C`). -/
theorem mkExtCodeC_extRC {C : Nat} (hC : 4 ≤ C)
    {gS : I.smp.Samp → Gen} {lS rS : I.smp.Samp → Nat}
    {XS : (s : I.smp.Samp) → (I.smp.sDom s).denote → Nat}
    {gQ : I.Tag → Gen} {lQ rQ : I.Tag → Nat}
    {XQ : (g : I.Tag) → (I.dom g).denote → Nat}
    {L : CompListHoles O I}
    (hS : ∀ s, rS s + 2 ≤ C)
    (hQ : ∀ g, rQ g + 2 ≤ C)
    (hL : CompListR C L) :
    ExtRC C (mkExtCodeC gS lS rS XS gQ lQ rQ XQ L) where
  ite := reqC_ite (by omega)
  caseOpt := reqC_caseOpt hC
  caseSum := reqC_caseSum hC
  sample s := reqC_prim (by omega) (hS s)
  query g := reqC_prim (by omega) (hQ g)
  iter _ := reqC_iter (by omega)
  findM := hL.findM
  anyM := hL.anyM
  mapM := hL.mapM
  consumeFirstM := hL.consumeFirstM
  foldM := hL.foldM

end Assemble

end Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
