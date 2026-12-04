/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.Templates.ScalarListsTables  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.ListLoops  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.ListMap  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.LoopBaseExt  -- proof-setup: allow-public-import

/-!
# Touched-address sidecar for `Loop`, `ListLoops`, `ListMap`, and `LoopBaseExt` (`LoopAndListLoops`)

Untrusted, strictly additive sidecar proving touched-address bounds (`BlockExitsTouched`,
`ExprTouched`, `ExprOKT`, `GenOKT`, `ExtOKOnT`) for:
* `Templates.Loop`: re-exports `loopFn_touchedBelow` and `loop_blockExitsTouched`;
* `Templates.ListLoops`: `dwFn_pc`, `dwFn_touchedBelow`, `dw_blockExitsTouched`;
* `Templates.ListMap`: `fillBody_instrsTouchedBelow`, `fillG_pc`, `fillG_touchedBelow`,
  `ExprTouched_mapB`, `ExprOKT_mapB`, `gen_mapB_OKT`, `mapB_okT`, `mapB_ok35T`,
  `ExprTouched_foldrB`, `ExprOKT_foldrB`, `gen_foldrB_OKT`, `foldrB_okT`, `foldrB_ok35T`;
* `Compile.LoopBaseExt`: `loopBase_extOKOnT_of_search` (discharging `mapB_ok`, `foldrB_ok`, and
  vacuous `op_ok` on `loopBase O`, parameterized over `findB_ok` and `anyB_ok` pending the
  `ListSearch` zero-mask fix).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Templates.LoopAndListLoops

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMCond RAMBinOp
  Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_pc goto_data condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots Repr
  FrameDiscipline EnvFitsW ValFitsW exprFitsW cellPtr)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre ExprOK)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll AgreeOn Repr_transfer
  execs_pc)
open Computational.Proofs.WordRAM.Compile.Compose (Mid pre_of_mid disc_repr FramePre.mono_head
  repr_keep)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen loopX foldrX)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (pre_fits)
open Computational.Proofs.WordRAM.Compile.Templates.Loop (loopCode loopFn)
open Computational.Proofs.WordRAM.Compile.Templates.ListLoops (dwFn dwTime dw_det
  blockSpec_pointwise)
open Computational.Proofs.WordRAM.Compile.Templates.ListMap (r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
  r13 fillBody initDW mapEntry mapFillPre mapPost mapExit foldrEntry foldrFillPre foldrPost
  initDW_length mapFillPre_length foldrFillPre_length fillBody_exec initDW_exec mapEntry_exec
  mapFillPre_exec mapPost_exec mapExit_exec foldrEntry_exec foldrFillPre_exec foldrPost_exec
  sum_map_le_linear drop_zipIdx drop_range foldrX_add_const foldrX_le_linear agree_of_mid
  chainCells_nil cellWord fillCur fillCur_next fillG fill_spec mapT mapPreAlloc mapPreAlloc_succ
  mapPreAlloc_add2_le MCtx MapSt MapExitPre map_pre map_step' mapPreT mapPreG map_tail
  ExprOK_mapB codeMapB mapBLen mapBReq codeMapB_length codeMapB_pieces foldrAcc foldrT
  foldrPreAlloc foldrPreAlloc_succ foldrPreAlloc_le FCtx FoldrSt foldr_pre foldr_step' foldrG
  foldr_tail ExprOK_foldrB codeFoldrB foldrBLen foldrBReq codeFoldrB_length codeFoldrB_pieces)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow isSimpleAll
  InstrTouchedBelow InstrsTouchedBelow execs_touchedBelow BlockTouched BlockExitsTouched
  blockExitsTouched_of_det touchedBelow_of_det simple_blockExitsTouched
  blockExitsTouched_seq_of_left framePre_win_lt_hp repr_list_bounds ExprTouched ExprOKT GenOKT
  ExtOKOnT)
open Computational.Proofs.WordRAM.Compile.Touched.Templates.ScalarListsTables
  (loopFn_touchedBelow loop_blockExitsTouched)

/-! ## 1. Counted loop (`Templates.Loop`) and do-while loop (`Templates.ListLoops`) helpers -/

section LoopHelpers

variable {r : Nat}

/-- Re-export of `ScalarListsTables.loopFn_touchedBelow`. -/
theorem loopFn_touchedBelow' (o e : Nat) (B : List (RAMInstr r)) (Inv : Nat → RAMData r → Prop)
    (ceil : Nat)
    (hstep : ∀ k (c : RAMCfg r), Inv (k + 1) c.data →
      Inv k (execs B c).data ∧ InstrsTouchedBelow ceil B c) :
    ∀ (k : Nat) (c : RAMCfg r), Inv k c.data → TouchedBelow ceil c (loopFn o e B k c) :=
  loopFn_touchedBelow o e B Inv ceil hstep

/-- Re-export of `ScalarListsTables.loop_blockExitsTouched`. -/
theorem loop_blockExitsTouched' {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram r}
    {o : Nat} (rD rZ : Fin r) (B : List (RAMInstr r)) (Kmax : Nat)
    (K : RAMCfg r → Nat) (Pre : RAMCfg r → Prop) (I : RAMCfg r → Nat → RAMData r → Prop)
    (ceil : RAMCfg r → Nat)
    (hp : BlockAt p o (loopCode rD rZ o B))
    (hK : ∀ c, Pre c → K c ≤ Kmax)
    (hent : ∀ c, Pre c → I c (K c) c.data)
    (hcnt : ∀ c k d, I c k d → d.regs rD = k ∧ d.regs rZ = 0)
    (hstep : ∀ c₀ k c, I c₀ (k + 1) c.data → SafeAll w B c ∧ I c₀ k (execs B c).data)
    (htch : ∀ c₀ k c, Pre c₀ → I c₀ (k + 1) c.data → InstrsTouchedBelow (ceil c₀) B c) :
    BlockExitsTouched (spec := spec) w M p o (B.length + 2) Pre ceil :=
  loop_blockExitsTouched rD rZ B Kmax K Pre I ceil hp hK hent hcnt hstep htch

/-- Exit `pc` of `ListLoops.dwFn`. -/
theorem dwFn_pc {α : Type} (o e : Nat) (G : α → RAMCfg r → RAMCfg r) :
    ∀ (ys : List α) (y : α) (c : RAMCfg r), (dwFn o e G y ys c).pc = e
  | [], _, _ => rfl
  | z :: zs, y, c => dwFn_pc o e G zs z (goto (G y c) o)

/-- Pure `TouchedBelow` induction along `ListLoops.dwFn`, tracking `c.pc = o` at every iteration. -/
theorem dwFn_touchedBelow {α : Type} (o e : Nat) (G : α → RAMCfg r → RAMCfg r)
    (Inv : α → List α → RAMCfg r → Prop) (ceil : Nat)
    (hG0 : ∀ y c, c.pc = o → Inv y [] c → TouchedBelow ceil c (G y c))
    (hGS : ∀ y z zs c, c.pc = o → Inv y (z :: zs) c →
      Inv z zs (goto (G y c) o) ∧ TouchedBelow ceil c (G y c)) :
    ∀ (ys : List α) (y : α) (c : RAMCfg r), c.pc = o → Inv y ys c →
      TouchedBelow ceil c (dwFn o e G y ys c)
  | [], y, c, hpc, hI => TouchedBelow.goto_right.2 (hG0 y c hpc hI)
  | z :: zs, y, c, hpc, hI => by
    simp only [dwFn]
    obtain ⟨hI', hT⟩ := hGS y z zs c hpc hI
    exact hT.trans (dwFn_touchedBelow o e G Inv ceil hG0 hGS zs z (goto (G y c) o) rfl hI')

/-- `BlockExitsTouched` counterpart of `ListLoops.dw_det`. -/
theorem dw_blockExitsTouched {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram r}
    {α : Type} {o lb : Nat} (cnd : RAMCond r) (G : α → RAMCfg r → RAMCfg r) (tB : α → Nat)
    (Inv J : α → List α → RAMCfg r → Prop) (Fin : RAMCfg r → Prop) (B : RAMCfg r → Nat)
    (hbr : p[o + lb]? = some (.branch cnd o)) (hlb : 0 < lb)
    (hB : ∀ y ys, BlockSpec (spec := spec) w M p o lb (Inv y ys)
      (fun c c' => c' = G y c ∧ J y ys c') (tB y) (fun c => pure (some (G y c))))
    (hJ0 : ∀ y c, J y [] c → condHolds c cnd = false ∧ Fin (goto c (o + (lb + 1))))
    (hJS : ∀ y z zs c, J y (z :: zs) c → condHolds c cnd = true ∧ Inv z zs (goto c o))
    (hTB : ∀ ceil y ys c, c.pc = o → Inv y ys c → B c ≤ ceil → TouchedBelow ceil c (G y c))
    (hBmono : ∀ y z zs c, c.pc = o → Inv y (z :: zs) c → B (goto (G y c) o) ≤ B c) :
    ∀ ys y, BlockExitsTouched (spec := spec) w M p o (lb + 1) (Inv y ys) B := by
  intro ys y
  refine blockExitsTouched_of_det (dw_det cnd G tB Inv J Fin hbr hlb hB hJ0 hJS ys y)
    fun c₀ hpc₀ hI₀ => ?_
  refine dwFn_touchedBelow o (o + (lb + 1)) G
    (fun y' ys' c => Inv y' ys' c ∧ B c ≤ B c₀) (B c₀)
    (fun y' c hpc ⟨hI, hBc⟩ => hTB (B c₀) y' [] c hpc hI hBc)
    (fun y' z zs c hpc ⟨hI, hBc⟩ => ?_) ys y c₀ hpc₀ ⟨hI₀, le_rfl⟩
  obtain ⟨⟨_, -, hJ⟩, -⟩ := (hB y' (z :: zs)).post c ⟨hpc, hI⟩ (G y' c) (by simp)
  exact ⟨⟨(hJS y' z zs (G y' c) hJ).2, (hBmono y' z zs c hpc hI).trans hBc⟩,
    hTB (B c₀) y' (z :: zs) c hpc hI hBc⟩

end LoopHelpers

/-! ## 2. Straight-line block touched helpers for `ListMap` -/

@[simp] theorem mapExit_isSimpleAll : isSimpleAll mapExit = true := rfl

theorem fillBody_instrsTouchedBelow (B : Nat) {c : RAMCfg numRegs}
    (h6 : c.data.regs r6 = 1)
    (hr8 : c.data.regs r8 + 1 < B)
    (hnext : c.data.mem (c.data.regs r8 + 1) < B)
    (hhp : c.data.regs regHp + 1 < B) :
    InstrsTouchedBelow B fillBody c := by
  simp +decide only [fillBody, r6, r7, r8, regHp, InstrsTouchedBelow, InstrTouchedBelow, exec,
    RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true, ite_false, true_and,
    and_true] at h6 hr8 hnext hhp ⊢
  rw [h6]
  exact ⟨hr8, hnext, hhp⟩

theorem initDW_instrsTouchedBelow (B : Nat) {c : RAMCfg numRegs}
    (h6 : c.data.regs r6 = 1)
    (hr3 : c.data.regs r3 < B)
    (hr5 : c.data.regs r5 + 1 < B) :
    InstrsTouchedBelow B initDW c := by
  simp +decide only [initDW, r3, r5, r6, r7, regHp, InstrsTouchedBelow, InstrTouchedBelow, exec,
    RAMBinOp.eval, set_regs, Function.update_apply, ite_true, true_and, and_true] at h6 hr3 hr5 ⊢
  rw [h6]
  exact ⟨hr3, hr5⟩

theorem mapEntry_instrsTouchedBelow (K dst B : Nat) {c : RAMCfg numRegs}
    (hd0 : c.data.regs regFp + dst < B)
    (hhdr : c.data.mem (c.data.regs regFp + dst) < B) :
    InstrsTouchedBelow B (mapEntry K dst) c := by
  simp +decide only [mapEntry, r2, r5, r6, r8, r9, r12, regFp, InstrsTouchedBelow,
    InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, Function.update_apply, ite_true, ite_false,
    true_and, and_true] at hd0 hhdr ⊢
  exact ⟨hd0, hhdr⟩

theorem mapFillPre_instrsTouchedBelow (B : Nat) {c : RAMCfg numRegs}
    (h6 : c.data.regs r6 = 1)
    (hr2 : c.data.regs r2 + 2 < B)
    (hhp : c.data.regs regHp < B) :
    InstrsTouchedBelow B mapFillPre c := by
  simp +decide only [mapFillPre, r2, r3, r5, r6, r9, r12, regHp, InstrsTouchedBelow,
    InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, Function.update_apply, ite_true,
    ite_false, true_and, and_true] at h6 hr2 hhp ⊢
  rw [h6]
  exact ⟨by omega, hhp, by omega⟩

theorem mapPost_instrsTouchedBelow (dst B : Nat) {c : RAMCfg numRegs}
    (hd4 : c.data.regs regFp + (dst + 4) < B)
    (hptr : c.data.mem (c.data.regs regFp + (dst + 1)) - 1 < B)
    (hhp1 : c.data.regs regHp + 1 < B) :
    InstrsTouchedBelow B (mapPost dst) c := by
  simp +decide only [mapPost, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, regFp, regHp,
    InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem,
    Function.update_apply, ite_true, ite_false, true_and, and_true]
    at hd4 hptr hhp1 ⊢
  exact ⟨hd4, by omega, by omega, by omega, hptr, by omega, hhp1, by omega, by omega, by omega⟩

theorem mapExit_instrsTouchedBelow (B : Nat) {c : RAMCfg numRegs}
    (h6 : c.data.regs r6 = 1)
    (hr2 : c.data.regs r2 < B)
    (hhp1 : c.data.regs regHp + 1 < B) :
    InstrsTouchedBelow B mapExit c := by
  simp +decide only [mapExit, r2, r6, r7, r9, r12, regHp, InstrsTouchedBelow, InstrTouchedBelow,
    exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true, ite_false, true_and,
    and_true] at h6 hr2 hhp1 ⊢
  rw [h6]
  exact ⟨by omega, hhp1, hr2⟩

theorem foldrEntry_instrsTouchedBelow (K dst B : Nat) {c : RAMCfg numRegs}
    (hd1 : c.data.regs regFp + (dst + 1) < B)
    (hhdr : c.data.mem (c.data.regs regFp + (dst + 1)) < B) :
    InstrsTouchedBelow B (foldrEntry K dst) c := by
  simp +decide only [foldrEntry, r2, r3, r5, r6, r8, r9, r12, regFp, InstrsTouchedBelow,
    InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, Function.update_apply, ite_true, ite_false,
    true_and, and_true] at hd1 hhdr ⊢
  exact ⟨by omega, hhdr⟩

theorem foldrFillPre_instrsTouchedBelow (B : Nat) {c : RAMCfg numRegs}
    (h6 : c.data.regs r6 = 1)
    (hr3 : c.data.regs r3 + 1 < B) :
    InstrsTouchedBelow B foldrFillPre c := by
  simp +decide only [foldrFillPre, r3, r5, r6, r12, regHp, InstrsTouchedBelow, InstrTouchedBelow,
    exec, RAMBinOp.eval, set_regs, Function.update_apply, ite_true, true_and,
    and_true] at h6 hr3 ⊢
  rw [h6]
  exact hr3

theorem foldrPost_instrsTouchedBelow (dst B : Nat) {c : RAMCfg numRegs}
    (hd4 : c.data.regs regFp + (dst + 4) < B)
    (hptr : c.data.mem (c.data.regs regFp + (dst + 1)) - 1 < B) :
    InstrsTouchedBelow B (foldrPost dst) c := by
  simp +decide only [foldrPost, r2, r3, r4, r5, r6, r7, r8, r10, r11, r12, regFp,
    InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem,
    Function.update_apply, ite_true, ite_false, true_and, and_true]
    at hd4 hptr ⊢
  exact ⟨hd4, by omega, by omega, hptr, by omega, by omega, by omega⟩

/-! ## 3. Shared forward array-fill loop (`fillG`) touched bound -/

section FillTouched

variable {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

theorem fillG_pc (oF n : Nat) (c : RAMCfg numRegs) (hn1 : 1 ≤ n) :
    (fillG oF n c).pc = oF + 6 := by
  unfold fillG
  cases hr : List.range n with
  | nil =>
    have := congrArg List.length hr
    simp at this; omega
  | cons k0 ks => exact dwFn_pc oF (oF + 6) _ ks k0 c

theorem fillG_touchedBelow {t : Ty S} {hb oF hdr n ceil : Nat} {L : List t.denote}
    (c₁ c₀ : RAMCfg numRegs)
    (hpc₀ : c₀.pc = oF)
    (hrL : Repr w enc hb (c₁.data.regs regHp) c₁.data.mem (.list t) L hdr)
    (hn1 : 1 ≤ n) (hnL : n ≤ L.length)
    (hhp0 : c₀.data.regs regHp = c₁.data.regs regHp)
    (hr6 : c₀.data.regs r6 = 1) (hr8 : c₀.data.regs r8 = hdr)
    (hag : AgreeOn hb (c₁.data.regs regHp) c₁.data.mem c₀.data.mem)
    (hceil : c₁.data.regs regHp + n < ceil) :
    TouchedBelow ceil c₀ (fillG oF n c₀) := by
  set H0 := c₁.data.regs regHp
  obtain ⟨_, hLb, hLp, _, hcells⟩ := repr_list_bounds hrL
  have hcurB : ∀ k, k < n →
      hb ≤ fillCur c₁.data.mem hdr k ∧ fillCur c₁.data.mem hdr k + 2 ≤ H0 := by
    intro k hk
    cases k with
    | zero => exact ⟨hLb, hLp⟩
    | succ j => exact ⟨(hcells j (by omega)).1, (hcells j (by omega)).2.1⟩
  unfold fillG
  cases hr : List.range n with
  | nil => exact TouchedBelow.refl ceil c₀
  | cons k0 ks =>
    obtain ⟨_, hk0, _⟩ := drop_range (k := 0) (by simpa using hr)
    let Inv : Nat → List Nat → RAMCfg numRegs → Prop := fun k ks c =>
      (List.range n).drop k = k :: ks ∧
      c.data.regs regHp = H0 + k ∧
      c.data.regs r6 = 1 ∧
      c.data.regs r8 = fillCur c₁.data.mem hdr k ∧
      (∀ a, a ≤ H0 → c.data.mem a = c₀.data.mem a)
    have hstep : ∀ k ks (c : RAMCfg numRegs), Inv k ks c →
        ((List.range n).drop (k + 1) = ks ∧
          (execs fillBody c).data.regs regHp = H0 + (k + 1) ∧
          (execs fillBody c).data.regs r6 = 1 ∧
          (execs fillBody c).data.regs r8 = fillCur c₁.data.mem hdr (k + 1) ∧
          (∀ a, a ≤ H0 → (execs fillBody c).data.mem a = c₀.data.mem a)) ∧
        TouchedBelow ceil c (execs fillBody c) := by
      intro k ks' c ⟨hd, hhp, e6, e8, hle⟩
      obtain ⟨hkn, _, hdrop⟩ := drop_range hd
      obtain ⟨hc1, hc2⟩ := hcurB k hkn
      obtain ⟨_, p2, _⟩ := hcells k (by omega)
      obtain ⟨fm, _, fhp, _, _, f6, _, f8, _, _⟩ := fillBody_exec c
      have hptr1 : c.data.mem (c.data.regs r8 + 1) = fillCur c₁.data.mem hdr (k + 1) := by
        rw [e8, hle _ (by omega), hag _ (by omega) (by omega), fillCur_next c₁.data.mem hdr k]
      have hT : TouchedBelow ceil c (execs fillBody c) :=
        execs_touchedBelow (fillBody_instrsTouchedBelow ceil e6
          (by rw [e8]; omega)
          (by rw [hptr1]; simp only [fillCur]; omega)
          (by rw [hhp]; omega))
      refine ⟨⟨hdrop, by rw [fhp, hhp, e6, Nat.add_assoc], f6.trans e6,
        by rw [f8, e6, hptr1], fun a ha => ?_⟩, hT⟩
      rw [fm, hhp, e6, Function.update_of_ne (by omega), hle a ha]
    refine dwFn_touchedBelow oF (oF + 6) (fun _ => execs fillBody) Inv ceil
      (fun k c _ hI => (hstep k [] c hI).2)
      (fun k z zs c _ hI => ?_) ks k0 c₀ hpc₀ ?_
    · obtain ⟨⟨hdrop, hhp', e6', e8', hle'⟩, hT⟩ := hstep k (z :: zs) c hI
      obtain ⟨_, hz, _⟩ := drop_range hdrop
      subst hz
      exact ⟨⟨hdrop, hhp', e6', e8', hle'⟩, hT⟩
    · subst hk0
      exact ⟨by simpa using hr, by simpa using hhp0, hr6, by simpa [fillCur] using hr8,
        fun _ _ => rfl⟩

end FillTouched

/-! ## 4. `mapB` touched bound, `ExprOKT`, and `GenOKT` -/

section MapTouched

variable {S : Sig} {O : Ops S} {w B : Nat} {M : RAMMacros}
  {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs}

theorem mapPreG_touchedBelow {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {Γ : List (Ty S)} {t u : Ty S}
    (f : Expr O (t :: Γ) u) (ρ : Env Γ) (offs : Slots) (hb dst room K oE lf ceil : Nat)
    (L Ls : List t.denote) (tf : t.denote → Nat)
    (gF : t.denote → RAMCfg numRegs → RAMCfg numRegs)
    (hf : ∀ x, BlockSpec (spec := spec) w M p (oE + 25) lf
      (fun c => FramePre w enc (.cons x ρ) ((dst + 3) :: offs) hb (dst + 4) (room - 4) (tf x) c ∧
        exprFitsW w enc f (.cons x ρ))
      (fun c c' => c' = gF x c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc u hb (dst + 4) (room - 4) (tf x) c (f.eval (.cons x ρ)) c')
      (tf x) (fun c => pure (some (gF x c))))
    (hTf : ∀ x, BlockTouched (spec := spec) w M p (oE + 25) lf
      (fun c => FramePre w enc (.cons x ρ) ((dst + 3) :: offs) hb (dst + 4) (room - 4) (tf x) c ∧
        exprFitsW w enc f (.cons x ρ))
      (fun c => c.data.regs regHp + tf x))
    (hFB : BlockAt p (oE + 16) fillBody)
    (hbrF : p[oE + 21]? = some (.branch (.lt regHp r12) (oE + 16)))
    (c₁ : RAMCfg numRegs) (_hpc₁ : c₁.pc = oE)
    (hctx : MCtx (w := w) (enc := enc) ρ offs t hb dst room K (mapT tf Ls) c₁ L Ls tf)
    (hval : ∀ x ∈ Ls, ValFitsW w enc t x)
    (hff : ∀ x ∈ Ls, exprFitsW w enc f (.cons x ρ))
    (hceil : c₁.data.regs regHp + mapT tf Ls ≤ ceil) :
    TouchedBelow ceil c₁ (mapPreG K dst oE lf Ls (fun y => execs (mapPost dst) ∘ gF y.1) c₁) := by
  set F : t.denote → u.denote := fun x => f.eval (.cons x ρ)
  have hctx' := hctx
  obtain ⟨hroom, hpre, hrL, hK, hLs, _⟩ := hctx
  obtain ⟨_, hhf, _, hwin, hbh⟩ := pre_fits hpre
  obtain ⟨_, _, hLp, hLlen, _⟩ := repr_list_bounds hrL
  have hlenLs : Ls.length = K - (K - L.length) := by
    subst hLs; simp only [List.length_take]; omega
  have h24 : 24 ≤ mapT tf Ls := by simp [mapT]
  have hT_ent : TouchedBelow ceil c₁ (execs (mapEntry K dst) c₁) :=
    execs_touchedBelow (mapEntry_instrsTouchedBelow K dst ceil
      (by have := framePre_win_lt_hp hpre (j := 0) (by omega); omega)
      (by omega))
  obtain ⟨em, efp, ehp, er2, er6, er8, er9, er12, eqs⟩ := mapEntry_exec K dst c₁
  rw [hLlen, ← hlenLs] at er12
  unfold mapPreG
  dsimp only
  cases hz : Ls.reverse.zipIdx with
  | nil => exact TouchedBelow.goto_right.2 hT_ent
  | cons y ys =>
    have hn1 : 1 ≤ Ls.length := by
      have := congrArg List.length hz; simp at this; omega
    have hnL : Ls.length ≤ L.length := by subst hLs; simp
    obtain ⟨_, hy0, _⟩ := drop_zipIdx (k := 0) (by simpa using hz)
    have hy2 : y.2 = 0 := congrArg Prod.snd hy0
    have hnH : Ls.length + 2 ≤ mapT tf Ls := by
      simpa [mapPreAlloc] using mapPreAlloc_add2_le tf Ls 0
    let cB := goto (execs (mapEntry K dst) c₁) (oE + 10)
    let cFP := execs mapFillPre cB
    have hT_FP : TouchedBelow ceil cB cFP :=
      execs_touchedBelow (mapFillPre_instrsTouchedBelow ceil er6
        (by simp only [cB, goto_data, er2]; have := framePre_win_lt_hp hpre (j := 2) (by omega); omega)
        (by simp only [cB, goto_data, ehp]; omega))
    obtain ⟨fpm, fpfp, fphp, fpr3, fpr5, fpr6, fpr8, fpr12, fpqs⟩ := mapFillPre_exec cB
    simp only [cB, goto_data, em, efp, ehp, er2, er6, er8, er9, er12, Nat.add_assoc]
      at fpm fpfp fphp fpr3 fpr5 fpr6 fpr8 fpr12
    have fpqs' : cFP.queries = c₁.queries := fpqs.trans eqs
    have hpcFP : cFP.pc = oE + 16 := by
      simp [cFP, cB, execs_pc, mapFillPre_length]
    have hagFP : AgreeOn hb (c₁.data.regs regHp) c₁.data.mem cFP.data.mem := by
      intro a ha1 ha2
      rw [fpm, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    let cFill := fillG (oE + 16) Ls.length cFP
    have hT_Fill : TouchedBelow ceil cFP cFill :=
      fillG_touchedBelow c₁ cFP hpcFP hrL hn1 hnL fphp fpr6 fpr8 hagFP (by omega)
    have hbrF' : p[(oE + 16) + 5]? = some (.branch (.lt regHp r12) (oE + 16)) := by
      have heq : (oE + 16) + 5 = oE + 21 := by omega
      rwa [heq]
    have hFillS := fill_spec (spec := spec) (M := M) c₁ cFP hFB hbrF' hrL hn1 hnL fphp fpr6 fpr8
      fpr12 hagFP (hhf Ls.length (by omega))
    obtain ⟨⟨_, _, fq, ffp, fhp, fr3, fr5, fr6, fr7, fle, fj⟩, -⟩ :=
      hFillS.post cFP ⟨hpcFP, rfl⟩ cFill (by simp [cFill])
    let cInit := execs initDW cFill
    have hT_Init : TouchedBelow ceil cFill cInit :=
      execs_touchedBelow (initDW_instrsTouchedBelow ceil fr6
        (by rw [fr3, fpr3]; have := framePre_win_lt_hp hpre (j := 1) (by omega); omega)
        (by rw [fr5, fpr5]; have := framePre_win_lt_hp hpre (j := 3) (by omega); omega))
    have hpcInit : cInit.pc = oE + 25 := by
      rw [show cInit.pc = cFill.pc + initDW.length from execs_pc initDW cFill,
        show cFill.pc = oE + 16 + 6 from fillG_pc (oE + 16) Ls.length cFP hn1, initDW_length]
    obtain ⟨im, ifp, ihp, iqs⟩ := initDW_exec cFill
    have h3eq : c₁.data.regs regFp + (dst + (1 + 1)) + 1 = c₁.data.regs regFp + (dst + 3) := by
      omega
    rw [fr3, fr5, fr6, fr7, fhp, fpr3, fpr5, h3eq] at im
    let Inv : t.denote × Nat → List (t.denote × Nat) → RAMCfg numRegs → Prop := fun y' ys' c =>
      Ls.reverse.zipIdx.drop y'.2 = y' :: ys' ∧
      MapSt (w := w) (enc := enc) t u hb dst room c₁ Ls F tf y'.2 c
    have hI0 : Inv y ys cInit := by
      show Ls.reverse.zipIdx.drop y.2 = y :: ys ∧ MapSt _ _ _ _ _ _ _ _ _ y.2 cInit
      rw [hy2]
      refine ⟨by simpa using hz, iqs.trans (fq.trans fpqs'), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨ifp.trans (ffp.trans fpfp), by rw [ihp, fhp]; omega,
          by rw [ihp, fhp]; simp [mapPreAlloc], fun a ha hw => ?_⟩
        rw [im, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          fle a (by omega), fpm, Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      · rw [ihp, fhp]; omega
      · simp only [Nat.sub_zero, List.drop_length, List.map_nil]
        exact chainCells_nil w enc hb _ _ u _
      · rw [im, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          fle _ le_rfl, fpm, Function.update_of_ne (by omega), Function.update_self]
      · intro j hj
        rw [im, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact fj j (by omega)
      · rw [ifp.trans (ffp.trans fpfp), im, Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), fle _ (by omega), fpm, Function.update_self]
      · intro _
        rw [ifp.trans (ffp.trans fpfp)]
        refine ⟨by rw [im, Function.update_of_ne (by omega), Function.update_self]; omega,
          by rw [im, Function.update_self]; rfl⟩
    set G : t.denote × Nat → RAMCfg numRegs → RAMCfg numRegs :=
      fun y => execs (mapPost dst) ∘ gF y.1
    have hIter : ∀ y' ys' (c : RAMCfg numRegs), c.pc = oE + 25 → Inv y' ys' c →
        (Ls.reverse.zipIdx.drop (y'.2 + 1) = ys' ∧
          MapSt (w := w) (enc := enc) t u hb dst room c₁ Ls F tf (y'.2 + 1) (G y' c)) ∧
        TouchedBelow ceil c (G y' c) := by
      intro y' ys' c hpc hI
      obtain ⟨hm, hy, hdrop⟩ := drop_zipIdx hI.1
      have h1 : y'.1 = Ls.reverse[y'.2] := congrArg Prod.fst hy
      have htf_eq : tf y'.1 = tf Ls.reverse[y'.2] := congrArg tf h1
      have hmL : y'.2 < Ls.length := by simpa using hm
      have hFP_b : FramePre w enc (.cons y'.1 ρ) ((dst + 3) :: offs) hb (dst + 4) (room - 4)
          (tf y'.1) c ∧ exprFitsW w enc f (.cons y'.1 ρ) := by
        rw [h1]
        exact ⟨map_pre hctx' hval hI.2 hm, hff _ (List.mem_reverse.mp (List.getElem_mem hm))⟩
      have halloc_s := mapPreAlloc_succ tf Ls hm
      have halloc_le := mapPreAlloc_add2_le tf Ls (y'.2 + 1)
      have hmid_c := hI.2.2.1
      have hfp_c : c.data.regs regFp = c₁.data.regs regFp := hmid_c.1
      have hhp_lo : c₁.data.regs regHp ≤ c.data.regs regHp := hmid_c.2.1
      have hhp_c : c.data.regs regHp ≤ c₁.data.regs regHp + mapPreAlloc tf Ls y'.2 := hmid_c.2.2.1
      have hTb1 : TouchedBelow ceil c (gF y'.1 c) :=
        (touchedBelow_of_det (hf y'.1) (hTf y'.1) hpc hFP_b).mono (by omega)
      obtain ⟨⟨_, _, hqF, hdF⟩, -⟩ := (hf y'.1).post c ⟨hpc, hFP_b⟩ (gF y'.1 c) (by simp)
      obtain ⟨_, hst', _, _, _, _, _, _⟩ := map_step' hctx' hI.2 hm h1 hqF hdF
      have hfp_c' : (gF y'.1 c).data.regs regFp = c₁.data.regs regFp := hdF.1.trans hfp_c
      have hslot1_c := (hI.2.2.2.2.2.2.2.2 hmL).1
      rw [hfp_c] at hslot1_c
      have hkeep1 : (gF y'.1 c).data.mem (c₁.data.regs regFp + (dst + 1)) =
          c.data.mem (c₁.data.regs regFp + (dst + 1)) :=
        hdF.2.2.2.2 _ (by omega) (Or.inl (by omega))
      have hhp_c' : (gF y'.1 c).data.regs regHp ≤ c.data.regs regHp + tf y'.1 := hdF.2.2.1
      have hTb2 : TouchedBelow ceil (gF y'.1 c) (G y' c) :=
        execs_touchedBelow (mapPost_instrsTouchedBelow dst ceil
          (by rw [hfp_c']; have := framePre_win_lt_hp hpre (j := 4) (by omega); omega)
          (by rw [hfp_c', hkeep1, hslot1_c]; omega)
          (by omega))
      exact ⟨⟨hdrop, hst'⟩, hTb1.trans hTb2⟩
    have hT_DW : TouchedBelow ceil cInit
        (dwFn (oE + 25) ((oE + 25) + (lf + 21 + 1)) G y ys cInit) :=
      dwFn_touchedBelow (oE + 25) ((oE + 25) + (lf + 21 + 1)) G Inv ceil
        (fun y' c hpc hI => (hIter y' [] c hpc hI).2)
        (fun y' z zs c hpc hI => by
          obtain ⟨⟨hdrop, hst'⟩, hT⟩ := hIter y' (z :: zs) c hpc hI
          obtain ⟨_, hz', _⟩ := drop_zipIdx hdrop
          have hz2 : z.2 = y'.2 + 1 := congrArg Prod.snd hz'
          have hdrop' : Ls.reverse.zipIdx.drop z.2 = z :: zs := by rw [hz2]; exact hdrop
          have hst'' : MapSt (w := w) (enc := enc) t u hb dst room c₁ Ls F tf z.2
              (goto (G y' c) (oE + 25)) := by
            rw [hz2]; exact hst'
          exact ⟨⟨hdrop', hst''⟩, hT⟩)
        ys y cInit hpcInit hI0
    exact hT_ent.trans ((TouchedBelow.goto_left.1 hT_FP).trans (hT_Fill.trans (hT_Init.trans hT_DW)))

/-- `ExprTouched` counterpart of `ListMap.ExprOK_mapB`. -/
theorem ExprTouched_mapB {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (f : Expr O (t :: Γ) u) (offs : Slots) (dst room o ll lf : Nat)
    (tl : Env Γ → Nat) (tf : Env (t :: Γ) → Nat) (hroom : 5 ≤ room)
    (hl : ExprOK w M enc p o ll l offs dst room tl)
    (hTl : ExprTouched w M enc p o ll l offs dst room tl)
    (hf : ExprOK w M enc p (o + ll + 25) lf f ((dst + 3) :: offs) (dst + 4) (room - 4) tf)
    (hTf : ExprTouched w M enc p (o + ll + 25) lf f ((dst + 3) :: offs) (dst + 4) (room - 4) tf)
    (hE : BlockAt p (o + ll) (mapEntry K dst))
    (hbr0 : p[o + ll + 9]? = some (.branch (.lt r12 r6) (o + ll + lf + 47)))
    (hFP : BlockAt p (o + ll + 10) mapFillPre)
    (hFB : BlockAt p (o + ll + 16) fillBody)
    (hbrF : p[o + ll + 21]? = some (.branch (.lt regHp r12) (o + ll + 16)))
    (hInit : BlockAt p (o + ll + 22) initDW)
    (hPost : BlockAt p (o + ll + 25 + lf) (mapPost dst))
    (hbr1 : p[o + ll + lf + 46]? = some (.branch (.lt r10 r11) (o + ll + 25)))
    (hExit : BlockAt p (o + ll + lf + 47) mapExit) :
    ExprTouched w M enc p o (ll + lf + 52) (.mapB K l f) offs dst room
      (fun ρ => tl ρ + mapT (fun x => tf (.cons x ρ)) ((l.eval ρ).take K)) := by
  intro ρ hb ι spec _ _
  set L := l.eval ρ
  set Ls := L.take K
  set tf' : t.denote → Nat := fun x => tf (.cons x ρ)
  set F : t.denote → u.denote := fun x => f.eval (.cons x ρ)
  set T := tl ρ + mapT tf' Ls
  obtain ⟨gL, hgL⟩ := hl ρ hb (spec := spec)
  choose gF hgF using fun x : t.denote => hf (.cons x ρ) hb (spec := spec)
  have hPreL : ∀ c : RAMCfg numRegs,
      FramePre w enc ρ offs hb dst room T c ∧ exprFitsW w enc (.mapB K l f) ρ →
      FramePre w enc ρ offs hb dst room (tl ρ) c ∧ exprFitsW w enc l ρ :=
    fun c h => ⟨FramePre.mono_head h.1 (by omega), h.2.2.1⟩
  have hL' := hgL.mono
    (Pre' := fun c => c.pc = o ∧
      (FramePre w enc ρ offs hb dst room T c ∧ exprFitsW w enc (.mapB K l f) ρ))
    (fun c h => ⟨h.1, hPreL c h.2⟩) (fun _ _ _ h => h) le_rfl
  have hTl' := (hTl ρ hb (spec := spec)).mono (fun c _ h => hPreL c h) (fun _ _ _ => le_rfl)
  let gT : RAMCfg numRegs → RAMCfg numRegs :=
    mapPreG K dst (o + ll) lf Ls (fun y => execs (mapPost dst) ∘ gF y.1)
  have hbr0' : p[(o + ll) + 9]? = some (.branch (.lt r12 r6) ((o + ll) + (lf + 47))) := by
    have heq : (o + ll) + (lf + 47) = o + ll + lf + 47 := by omega
    rwa [heq]
  have hbr1' : p[(o + ll) + 25 + (lf + 21)]? =
      some (.branch (.lt r10 r11) ((o + ll) + 25)) := by
    have heq : (o + ll) + 25 + (lf + 21) = o + ll + lf + 46 := by omega
    rwa [heq]
  let PreTail := fun c₁ : RAMCfg numRegs =>
    MCtx (w := w) (enc := enc) ρ offs t hb dst room K (mapT tf' Ls) c₁ L Ls tf' ∧
    (∀ x ∈ Ls, ValFitsW w enc t x) ∧ (∀ x ∈ Ls, exprFitsW w enc f (.cons x ρ))
  have hTail : BlockSpec (spec := spec) w M p (o + ll) (lf + 47) PreTail
      (fun c₁ c' => c' = gT c₁ ∧
        MapExitPre (w := w) (enc := enc) u hb dst room c₁ (Ls.map F) (mapT tf' Ls) c')
      (mapPreT tf' Ls) (fun c₁ => pure (some (gT c₁))) := by
    refine blockSpec_pointwise (fun c₁ _ hpre => ?_)
    exact (map_tail f ρ offs hb dst room K (mapT tf' Ls) L Ls tf' (o + ll) lf gF hgF
      hE hbr0' hFP hFB hbrF hInit hPost hbr1' c₁ hpre.1 hpre.2.1 hpre.2.2).mono (fun _ h => h)
      (by rintro c c' ⟨-, rfl⟩ ⟨hpc, h1, h2⟩; exact ⟨hpc, h1, h2⟩) le_rfl
  have hTailT : BlockExitsTouched (spec := spec) w M p (o + ll) (lf + 47) PreTail
      (fun c₁ => c₁.data.regs regHp + mapT tf' Ls) :=
    blockExitsTouched_of_det hTail fun c₁ hpc₁ hpre =>
      mapPreG_touchedBelow f ρ offs hb dst room K (o + ll) lf (c₁.data.regs regHp + mapT tf' Ls)
        L Ls tf' gF hgF (fun x => hTf (.cons x ρ) hb (spec := spec)) hFB hbrF c₁ hpc₁ hpre.1
        hpre.2.1 hpre.2.2 le_rfl
  have hExit' : BlockAt p ((o + ll) + (lf + 47)) mapExit := by
    have heq : (o + ll) + (lf + 47) = o + ll + lf + 47 := by omega
    rwa [heq]
  have hExT : BlockExitsTouched (spec := spec) w M p ((o + ll) + (lf + 47)) 5
      (fun cM => cM.data.regs r6 = 1 ∧ cM.data.regs r2 < cM.data.regs regHp + 2)
      (fun cM => cM.data.regs regHp + 2) :=
    simple_blockExitsTouched mapExit hExit' mapExit_isSimpleAll fun cM _ ⟨h6, h2⟩ =>
      mapExit_instrsTouchedBelow (cM.data.regs regHp + 2) h6 h2 (by omega)
  have hTailEx : BlockExitsTouched (spec := spec) w M p (o + ll) ((lf + 47) + 5) PreTail
      (fun c₁ => c₁.data.regs regHp + mapT tf' Ls) := by
    refine blockExitsTouched_seq_of_left hTail hTailT.toBlockTouched hExT
      (fun _ _ _ => le_rfl) ?_
    rintro c₁ cM _ ⟨⟨_, hF₁, _, _, _, _⟩, _, _⟩ _ ⟨rfl, _, hmT, er2, er6, _, _⟩
    have h2 : 2 ≤ mapT tf' Ls := by simp [mapT]
    have hd0 := framePre_win_lt_hp hF₁ (j := 0) (by omega)
    simp only [Nat.add_zero] at hd0
    have hhp_lo : c₁.data.regs regHp ≤ (gT c₁).data.regs regHp := hmT.2.1
    have hhp_hi : (gT c₁).data.regs regHp ≤ c₁.data.regs regHp + (mapT tf' Ls - 2) := hmT.2.2.1
    exact ⟨⟨er6, by rw [er2]; omega⟩, by omega⟩
  have hAll : BlockExitsTouched (spec := spec) w M p o (ll + ((lf + 47) + 5))
      (fun c => FramePre w enc ρ offs hb dst room T c ∧ exprFitsW w enc (.mapB K l f) ρ)
      (fun c => c.data.regs regHp + T) := by
    refine blockExitsTouched_seq_of_left hL' hTl' hTailEx (fun _ _ _ => by dsimp only [T]; omega) ?_
    rintro c c₁ _ ⟨hF0, hK, hfl, hff⟩ _ ⟨rfl, -, hdL⟩
    have hmL : Mid dst room (tl ρ) c (gL c) := Mid.ofDisc hdL
    have hF1 : FramePre w enc ρ offs hb dst room (mapT tf' Ls) (gL c) :=
      FramePre.mono_head (pre_of_mid hF0 hmL (by omega) le_rfl le_rfl) (by omega)
    have hvL := exprFitsW_val w enc l ρ hF0.2.2.2.2.2.2 hfl
    have hhpL : (gL c).data.regs regHp ≤ c.data.regs regHp + tl ρ := hdL.2.2.1
    exact ⟨⟨⟨hroom, hF1, disc_repr hdL, hK, rfl, le_rfl⟩,
      fun x hx => hvL.2 x (List.mem_of_mem_take hx), hff⟩, by dsimp only [T]; omega⟩
  have heq_len : ll + ((lf + 47) + 5) = ll + lf + 52 := by omega
  rw [heq_len] at hAll
  exact hAll.toBlockTouched

theorem ExprOKT_mapB {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (f : Expr O (t :: Γ) u) (offs : Slots) (dst room o ll lf : Nat)
    (tl : Env Γ → Nat) (tf : Env (t :: Γ) → Nat) (hroom : 5 ≤ room)
    (hl : ExprOKT w M enc p o ll l offs dst room tl)
    (hf : ExprOKT w M enc p (o + ll + 25) lf f ((dst + 3) :: offs) (dst + 4) (room - 4) tf)
    (hE : BlockAt p (o + ll) (mapEntry K dst))
    (hbr0 : p[o + ll + 9]? = some (.branch (.lt r12 r6) (o + ll + lf + 47)))
    (hFP : BlockAt p (o + ll + 10) mapFillPre)
    (hFB : BlockAt p (o + ll + 16) fillBody)
    (hbrF : p[o + ll + 21]? = some (.branch (.lt regHp r12) (o + ll + 16)))
    (hInit : BlockAt p (o + ll + 22) initDW)
    (hPost : BlockAt p (o + ll + 25 + lf) (mapPost dst))
    (hbr1 : p[o + ll + lf + 46]? = some (.branch (.lt r10 r11) (o + ll + 25)))
    (hExit : BlockAt p (o + ll + lf + 47) mapExit) :
    ExprOKT w M enc p o (ll + lf + 52) (.mapB K l f) offs dst room
      (fun ρ => tl ρ + mapT (fun x => tf (.cons x ρ)) ((l.eval ρ).take K)) :=
  ⟨ExprOK_mapB K l f offs dst room o ll lf tl tf hroom hl.1 hf.1 hE hbr0 hFP hFB hbrF hInit
      hPost hbr1 hExit,
    ExprTouched_mapB K l f offs dst room o ll lf tl tf hroom hl.1 hl.2 hf.1 hf.2 hE hbr0 hFP hFB
      hbrF hInit hPost hbr1 hExit⟩

/-- `GenOKT` counterpart of `ListMap.gen_mapB` (`28 ≤ B`). -/
theorem gen_mapB_OKT {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (f : Expr O (t :: Γ) u) {gl gf : Gen} {ll rl lf rf : Nat}
    {Xl : Env Γ → Nat} {Xf : Env (t :: Γ) → Nat}
    (hl : GenOKT w M enc B gl ll rl Xl l) (hf : GenOKT w M enc B gf lf rf Xf f) (hB28 : 28 ≤ B) :
    GenOKT w M enc B (codeMapB K gl ll gf lf) (mapBLen K ll lf) (mapBReq K rl rf)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ))) (Expr.mapB K l f) := by
  obtain ⟨hlL, tL, hbL, okL⟩ := hl
  obtain ⟨hlF, tF, hbF, okF⟩ := hf
  refine ⟨codeMapB_length K hlL hlF,
    fun ρ => tL ρ + mapT (fun x => tF (.cons x ρ)) ((l.eval ρ).take K),
    fun ρ => ?_, ?_⟩
  · simp only [mapT, Expr.cost]
    have hsum : (((l.eval ρ).take K).map (fun x => tF (.cons x ρ) + 28)).sum ≤
        (B * f.cost + 28) * ((l.eval ρ).take K).length +
          loopX K (l.eval ρ) (fun x => Xf (.cons x ρ)) :=
      sum_map_le_linear ((l.eval ρ).take K) (fun x _ => by have := hbF (.cons x ρ); omega)
    have hlen : ((l.eval ρ).take K).length ≤ K := List.length_take_le K (l.eval ρ)
    have hstep : B * f.cost + 28 ≤ B * (f.cost + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have hprod : (B * f.cost + 28) * ((l.eval ρ).take K).length ≤ B * (K * (f.cost + 1)) := by
      calc (B * f.cost + 28) * ((l.eval ρ).take K).length
          ≤ (B * (f.cost + 1)) * K := Nat.mul_le_mul hstep hlen
        _ = B * (K * (f.cost + 1)) := by rw [Nat.mul_comm _ K, Nat.mul_left_comm]
    have hmul : B * (l.cost + K * (f.cost + 1) + 1) =
        B * l.cost + B * (K * (f.cost + 1)) + B := by simp only [Nat.mul_add, Nat.mul_one]
    have := hbL ρ
    omega
  intro p offs dst room o hr hblk
  simp only [mapBReq] at hr
  obtain ⟨hL, hE, hbr0, hFP, hFB, hbrF, hInit, hF, hPost, hbr1, hExit⟩ :=
    codeMapB_pieces hlL hlF hblk
  exact ExprOKT_mapB K l f offs dst room o ll lf tL tF (by omega)
    (okL p offs dst room o (by omega) hL)
    (okF p ((dst + 3) :: offs) (dst + 4) (room - 4) (o + ll + 25) (by omega) hF)
    hE hbr0 hFP hFB hbrF hInit hPost hbr1 hExit

theorem mapB_okT {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (f : Expr O (t :: Γ) u) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gf : Gen)
    (lf rf : Nat) (Xf : Env (t :: Γ) → Nat)
    (hl : GenOKT w M enc 28 gl ll rl Xl l) (hf : GenOKT w M enc 28 gf lf rf Xf f) :
    GenOKT w M enc 28 (codeMapB K gl ll gf lf) (mapBLen K ll lf) (mapBReq K rl rf)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ))) (Expr.mapB K l f) :=
  gen_mapB_OKT K l f hl hf (by omega)

theorem mapB_ok35T {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (f : Expr O (t :: Γ) u) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gf : Gen)
    (lf rf : Nat) (Xf : Env (t :: Γ) → Nat)
    (hl : GenOKT w M enc 35 gl ll rl Xl l) (hf : GenOKT w M enc 35 gf lf rf Xf f) :
    GenOKT w M enc 35 (codeMapB K gl ll gf lf) (mapBLen K ll lf) (mapBReq K rl rf)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ))) (Expr.mapB K l f) :=
  gen_mapB_OKT K l f hl hf (by omega)

end MapTouched

/-! ## 5. `foldrB` touched bound, `ExprOKT`, and `GenOKT` -/

section FoldrTouched

variable {S : Sig} {O : Ops S} {w B : Nat} {M : RAMMacros}
  {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs}

theorem foldrG_touchedBelow {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {Γ : List (Ty S)} {t u : Ty S}
    (f : Expr O (t :: u :: Γ) u) (ρ : Env Γ) (offs : Slots) (hb dst room K oE lf ceil : Nat)
    (L Ls : List t.denote) (z0 : u.denote) (tf : t.denote → u.denote → Nat)
    (gF : t.denote → u.denote → RAMCfg numRegs → RAMCfg numRegs)
    (hf : ∀ x acc, BlockSpec (spec := spec) w M p (oE + 22) lf
      (fun c => FramePre w enc (.cons x (.cons acc ρ)) ((dst + 3) :: dst :: offs)
        hb (dst + 4) (room - 4) (tf x acc) c ∧ exprFitsW w enc f (.cons x (.cons acc ρ)))
      (fun c c' => c' = gF x acc c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc u hb (dst + 4) (room - 4) (tf x acc) c
          (f.eval (.cons x (.cons acc ρ))) c')
      (tf x acc) (fun c => pure (some (gF x acc c))))
    (hTf : ∀ x acc, BlockTouched (spec := spec) w M p (oE + 22) lf
      (fun c => FramePre w enc (.cons x (.cons acc ρ)) ((dst + 3) :: dst :: offs)
        hb (dst + 4) (room - 4) (tf x acc) c ∧ exprFitsW w enc f (.cons x (.cons acc ρ)))
      (fun c => c.data.regs regHp + tf x acc))
    (hFB : BlockAt p (oE + 13) fillBody)
    (hbrF : p[oE + 18]? = some (.branch (.lt regHp r12) (oE + 13)))
    (c₁ : RAMCfg numRegs) (_hpc₁ : c₁.pc = oE)
    (hctx : FCtx (w := w) (enc := enc) ρ offs t u hb dst room K
      (foldrT (fun x acc => f.eval (.cons x (.cons acc ρ))) tf Ls z0) c₁ L Ls z0
      (fun x acc => f.eval (.cons x (.cons acc ρ))) tf)
    (hvL : ∀ x ∈ Ls, ValFitsW w enc t x) (hvZ : ValFitsW w enc u z0)
    (hff : ∀ (j : Nat) (x : t.denote), Ls[j]? = some x →
      exprFitsW w enc f (.cons x (.cons
        ((Ls.drop (j + 1)).foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) z0) ρ)))
    (hceil : c₁.data.regs regHp +
      foldrT (fun x acc => f.eval (.cons x (.cons acc ρ))) tf Ls z0 ≤ ceil) :
    let step := fun x acc => f.eval (.cons x (.cons acc ρ))
    let G : t.denote × Nat → RAMCfg numRegs → RAMCfg numRegs :=
      fun y => execs (foldrPost dst) ∘ gF y.1 (foldrAcc step Ls z0 y.2)
    TouchedBelow ceil c₁ (foldrG K dst oE lf Ls G c₁) := by
  set step : t.denote → u.denote → u.denote := fun x acc => f.eval (.cons x (.cons acc ρ))
  set G : t.denote × Nat → RAMCfg numRegs → RAMCfg numRegs :=
    fun y => execs (foldrPost dst) ∘ gF y.1 (foldrAcc step Ls z0 y.2)
  set H := foldrT step tf Ls z0
  have hctx' := hctx
  obtain ⟨hroom, hpre, hrZ, hrL, hK, hLs, _⟩ := hctx
  obtain ⟨_, hhf, _, hwin, hbh⟩ := pre_fits hpre
  obtain ⟨_, _, hLp, hLlen, _⟩ := repr_list_bounds hrL
  have hlenLs : Ls.length = K - (K - L.length) := by
    subst hLs; simp only [List.length_take]; omega
  have h16 : 16 ≤ H := by simp [H, foldrT]
  have hT_ent : TouchedBelow ceil c₁ (execs (foldrEntry K dst) c₁) :=
    execs_touchedBelow (foldrEntry_instrsTouchedBelow K dst ceil
      (by have := framePre_win_lt_hp hpre (j := 1) (by omega); omega)
      (by omega))
  obtain ⟨em, efp, ehp, er3, er6, er8, er12, eqs⟩ := foldrEntry_exec K dst c₁
  rw [hLlen, ← hlenLs] at er12
  unfold foldrG
  dsimp only
  cases hz : Ls.reverse.zipIdx with
  | nil => exact TouchedBelow.goto_right.2 hT_ent
  | cons y ys =>
    have hn1 : 1 ≤ Ls.length := by
      have := congrArg List.length hz; simp at this; omega
    have hnL : Ls.length ≤ L.length := by subst hLs; simp
    obtain ⟨_, hy0, _⟩ := drop_zipIdx (k := 0) (by simpa using hz)
    have hy2 : y.2 = 0 := congrArg Prod.snd hy0
    have hnH : Ls.length + 16 ≤ H := by
      have hfx := foldrX_add_const step tf 22 Ls z0
      simp only [H, foldrT] at hfx ⊢; omega
    let cB := goto (execs (foldrEntry K dst) c₁) (oE + 10)
    let cFP := execs foldrFillPre cB
    have hT_FP : TouchedBelow ceil cB cFP :=
      execs_touchedBelow (foldrFillPre_instrsTouchedBelow ceil er6
        (by simp only [cB, goto_data, er3]; have := framePre_win_lt_hp hpre (j := 2) (by omega); omega))
    obtain ⟨fpm, fpfp, fphp, fpr3, fpr5, fpr6, fpr8, fpr12, fpqs⟩ := foldrFillPre_exec cB
    simp only [cB, goto_data, em, efp, ehp, er3, er6, er8, er12, Nat.add_assoc]
      at fpm fpfp fphp fpr3 fpr5 fpr6 fpr8 fpr12
    have h2eq : c₁.data.regs regFp + (dst + (1 + 1)) = c₁.data.regs regFp + (dst + 2) := by omega
    rw [h2eq] at fpm fpr5
    have fpqs' : cFP.queries = c₁.queries := fpqs.trans eqs
    have hpcFP : cFP.pc = oE + 13 := by
      simp [cFP, cB, execs_pc, foldrFillPre_length]
    have hagFP : AgreeOn hb (c₁.data.regs regHp) c₁.data.mem cFP.data.mem := by
      intro a ha1 ha2
      rw [fpm, Function.update_of_ne (by omega)]
    let cFill := fillG (oE + 13) Ls.length cFP
    have hT_Fill : TouchedBelow ceil cFP cFill :=
      fillG_touchedBelow c₁ cFP hpcFP hrL hn1 hnL fphp fpr6 fpr8 hagFP (by omega)
    have hbrF' : p[(oE + 13) + 5]? = some (.branch (.lt regHp r12) (oE + 13)) := by
      have heq : (oE + 13) + 5 = oE + 18 := by omega
      rwa [heq]
    have hFillS := fill_spec (spec := spec) (M := M) c₁ cFP hFB hbrF' hrL hn1 hnL fphp fpr6 fpr8
      fpr12 hagFP (hhf Ls.length (by omega))
    obtain ⟨⟨_, _, fq, ffp, fhp, fr3, fr5, fr6, fr7, fle, fj⟩, -⟩ :=
      hFillS.post cFP ⟨hpcFP, rfl⟩ cFill (by simp [cFill])
    let cInit := execs initDW cFill
    have hT_Init : TouchedBelow ceil cFill cInit :=
      execs_touchedBelow (initDW_instrsTouchedBelow ceil fr6
        (by rw [fr3, fpr3]; have := framePre_win_lt_hp hpre (j := 1) (by omega); omega)
        (by rw [fr5, fpr5]; have := framePre_win_lt_hp hpre (j := 3) (by omega); omega))
    have hpcInit : cInit.pc = oE + 22 := by
      rw [show cInit.pc = cFill.pc + initDW.length from execs_pc initDW cFill,
        show cFill.pc = oE + 13 + 6 from fillG_pc (oE + 13) Ls.length cFP hn1, initDW_length]
    obtain ⟨im, ifp, ihp, iqs⟩ := initDW_exec cFill
    have h3eq : c₁.data.regs regFp + (dst + 2) + 1 = c₁.data.regs regFp + (dst + 3) := by omega
    rw [fr3, fr5, fr6, fr7, fhp, fpr3, fpr5, h3eq] at im
    let Inv : t.denote × Nat → List (t.denote × Nat) → RAMCfg numRegs → Prop := fun y' ys' c =>
      Ls.reverse.zipIdx.drop y'.2 = y' :: ys' ∧
      FoldrSt (w := w) (enc := enc) t u hb dst room c₁ Ls z0 step tf y'.2 c
    have hI0 : Inv y ys cInit := by
      show Ls.reverse.zipIdx.drop y.2 = y :: ys ∧
        FoldrSt (w := w) (enc := enc) t u hb dst room c₁ Ls z0 step tf y.2 cInit
      rw [hy2]
      have hmid0 : Mid dst room (foldrPreAlloc step tf Ls z0 0) c₁ cInit := by
        refine ⟨ifp.trans (ffp.trans fpfp), by rw [ihp, fhp]; omega,
          by rw [ihp, fhp]; simp [foldrPreAlloc], fun a ha hw => ?_⟩
        rw [im, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          fle a (by omega), fpm, Function.update_of_ne (by omega)]
      refine ⟨by simpa using hz, iqs.trans (fq.trans fpqs'), hmid0, by rw [ihp, fhp]; omega,
        ?_, ?_, ?_, ?_⟩
      · simp only [foldrAcc, Nat.sub_zero, List.drop_length, List.foldr_nil]
        rw [ifp.trans (ffp.trans fpfp)]
        have hslot0 : cInit.data.mem (c₁.data.regs regFp + dst) =
            c₁.data.mem (c₁.data.regs regFp + dst) := by
          rw [im, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            fle _ (by omega), fpm, Function.update_of_ne (by omega)]
        rw [hslot0]
        exact Repr_transfer w enc (agree_of_mid hmid0 hwin) hmid0.2.1 u _ _ hrZ
      · intro j hj
        rw [im, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact fj j (by omega)
      · rw [ifp.trans (ffp.trans fpfp), im, Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), fle _ (by omega), fpm, Function.update_self]
      · intro _
        rw [ifp.trans (ffp.trans fpfp)]
        refine ⟨by rw [im, Function.update_of_ne (by omega), Function.update_self]; omega,
          by rw [im, Function.update_self]; rfl⟩
    have hIter : ∀ y' ys' (c : RAMCfg numRegs), c.pc = oE + 22 → Inv y' ys' c →
        (Ls.reverse.zipIdx.drop (y'.2 + 1) = ys' ∧
          FoldrSt (w := w) (enc := enc) t u hb dst room c₁ Ls z0 step tf (y'.2 + 1) (G y' c)) ∧
        TouchedBelow ceil c (G y' c) := by
      intro y' ys' c hpc hI
      obtain ⟨hm, hy, hdrop⟩ := drop_zipIdx hI.1
      have h1 : y'.1 = Ls.reverse[y'.2] := congrArg Prod.fst hy
      have hmL : y'.2 < Ls.length := by simpa using hm
      let acc := foldrAcc step Ls z0 y'.2
      have hFP_b : FramePre w enc (.cons y'.1 (.cons acc ρ)) ((dst + 3) :: dst :: offs)
          hb (dst + 4) (room - 4) (tf y'.1 acc) c ∧
          exprFitsW w enc f (.cons y'.1 (.cons acc ρ)) := by
        rw [h1]; exact foldr_pre f hctx' hvL hvZ hff hI.2 hm
      have halloc_s := foldrPreAlloc_succ step tf Ls z0 hm
      have halloc_le := foldrPreAlloc_le step tf Ls z0 (y'.2 + 1)
      have hmid_c := hI.2.2.1
      have hfp_c : c.data.regs regFp = c₁.data.regs regFp := hmid_c.1
      have hhp_lo : c₁.data.regs regHp ≤ c.data.regs regHp := hmid_c.2.1
      have hhp_c : c.data.regs regHp ≤ c₁.data.regs regHp + foldrPreAlloc step tf Ls z0 y'.2 :=
        hmid_c.2.2.1
      have htf_eq : tf y'.1 acc = tf Ls.reverse[y'.2] acc := congrArg (fun x => tf x acc) h1
      have hTb1 : TouchedBelow ceil c (gF y'.1 acc c) :=
        (touchedBelow_of_det (hf y'.1 acc) (hTf y'.1 acc) hpc hFP_b).mono
          (by dsimp only [acc] at *; omega)
      obtain ⟨⟨_, _, hqF, hdF⟩, -⟩ := (hf y'.1 acc).post c ⟨hpc, hFP_b⟩ (gF y'.1 acc c) (by simp)
      obtain ⟨_, hst', _, _⟩ := foldr_step' hctx' hI.2 hm h1 hqF hdF
      have hfp_c' : (gF y'.1 acc c).data.regs regFp = c₁.data.regs regFp :=
        hdF.1.trans hfp_c
      have hslot1_c := (hI.2.2.2.2.2.2.2 hmL).1
      rw [hfp_c] at hslot1_c
      have hkeep1 : (gF y'.1 acc c).data.mem (c₁.data.regs regFp + (dst + 1)) =
          c.data.mem (c₁.data.regs regFp + (dst + 1)) :=
        hdF.2.2.2.2 _ (by omega) (Or.inl (by omega))
      have hTb2 : TouchedBelow ceil (gF y'.1 acc c) (G y' c) :=
        execs_touchedBelow (foldrPost_instrsTouchedBelow dst ceil
          (by rw [hfp_c']; have := framePre_win_lt_hp hpre (j := 4) (by omega); omega)
          (by rw [hfp_c', hkeep1, hslot1_c]; omega))
      exact ⟨⟨hdrop, hst'⟩, hTb1.trans hTb2⟩
    have hT_DW : TouchedBelow ceil cInit
        (dwFn (oE + 22) ((oE + 22) + (lf + 15 + 1)) G y ys cInit) :=
      dwFn_touchedBelow (oE + 22) ((oE + 22) + (lf + 15 + 1)) G Inv ceil
        (fun y' c hpc hI => (hIter y' [] c hpc hI).2)
        (fun y' z zs c hpc hI => by
          obtain ⟨⟨hdrop, hst'⟩, hT⟩ := hIter y' (z :: zs) c hpc hI
          obtain ⟨_, hz', _⟩ := drop_zipIdx hdrop
          have hz2 : z.2 = y'.2 + 1 := congrArg Prod.snd hz'
          have hdrop' : Ls.reverse.zipIdx.drop z.2 = z :: zs := by rw [hz2]; exact hdrop
          have hst'' : FoldrSt (w := w) (enc := enc) t u hb dst room c₁ Ls z0 step tf z.2
              (goto (G y' c) (oE + 22)) := by
            rw [hz2]; exact hst'
          exact ⟨⟨hdrop', hst''⟩, hT⟩)
        ys y cInit hpcInit hI0
    exact hT_ent.trans ((TouchedBelow.goto_left.1 hT_FP).trans (hT_Fill.trans (hT_Init.trans hT_DW)))

/-- `ExprTouched` counterpart of `ListMap.ExprOK_foldrB`. -/
theorem ExprTouched_foldrB {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (z : Expr O Γ u) (f : Expr O (t :: u :: Γ) u) (offs : Slots) (dst room o lz ll lf : Nat)
    (tz tl : Env Γ → Nat) (tf : Env (t :: u :: Γ) → Nat) (hroom : 5 ≤ room)
    (hz : ExprOK w M enc p o lz z offs dst room tz)
    (hTz : ExprTouched w M enc p o lz z offs dst room tz)
    (hl : ExprOK w M enc p (o + lz) ll l offs (dst + 1) (room - 1) tl)
    (hTl : ExprTouched w M enc p (o + lz) ll l offs (dst + 1) (room - 1) tl)
    (hf : ExprOK w M enc p (o + lz + ll + 22) lf f ((dst + 3) :: dst :: offs) (dst + 4)
      (room - 4) tf)
    (hTf : ExprTouched w M enc p (o + lz + ll + 22) lf f ((dst + 3) :: dst :: offs) (dst + 4)
      (room - 4) tf)
    (hE : BlockAt p (o + lz + ll) (foldrEntry K dst))
    (hbr0 : p[o + lz + ll + 9]? = some (.branch (.lt r12 r6) (o + lz + ll + lf + 38)))
    (hFP : BlockAt p (o + lz + ll + 10) foldrFillPre)
    (hFB : BlockAt p (o + lz + ll + 13) fillBody)
    (hbrF : p[o + lz + ll + 18]? = some (.branch (.lt regHp r12) (o + lz + ll + 13)))
    (hInit : BlockAt p (o + lz + ll + 19) initDW)
    (hPost : BlockAt p (o + lz + ll + 22 + lf) (foldrPost dst))
    (hbr1 : p[o + lz + ll + lf + 37]? = some (.branch (.lt r10 r11) (o + lz + ll + 22))) :
    ExprTouched w M enc p o (ll + lz + lf + 38) (.foldrB K l z f) offs dst room
      (fun ρ => tz ρ + tl ρ +
        foldrT (fun x acc => f.eval (.cons x (.cons acc ρ)))
          (fun x acc => tf (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ)) := by
  intro ρ hb ι spec _ _
  set L := l.eval ρ
  set Ls := L.take K
  set z0 := z.eval ρ
  set step : t.denote → u.denote → u.denote := fun x acc => f.eval (.cons x (.cons acc ρ))
  set tf' : t.denote → u.denote → Nat := fun x acc => tf (.cons x (.cons acc ρ))
  set H := foldrT step tf' Ls z0
  set T := tz ρ + tl ρ + H
  obtain ⟨gZ, hgZ⟩ := hz ρ hb (spec := spec)
  obtain ⟨gL, hgL⟩ := hl ρ hb (spec := spec)
  choose gF hgF using fun (p_arg : t.denote × u.denote) =>
    hf (.cons p_arg.1 (.cons p_arg.2 ρ)) hb (spec := spec)
  let gF' : t.denote → u.denote → RAMCfg numRegs → RAMCfg numRegs := fun x acc => gF (x, acc)
  have hgF' : ∀ x acc, BlockSpec (spec := spec) w M p ((o + lz + ll) + 22) lf
      (fun c => FramePre w enc (.cons x (.cons acc ρ)) ((dst + 3) :: dst :: offs)
        hb (dst + 4) (room - 4) (tf' x acc) c ∧ exprFitsW w enc f (.cons x (.cons acc ρ)))
      (fun c c' => c' = gF' x acc c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc u hb (dst + 4) (room - 4) (tf' x acc) c
          (f.eval (.cons x (.cons acc ρ))) c')
      (tf' x acc) (fun c => pure (some (gF' x acc c))) :=
    fun x acc => hgF (x, acc)
  have hPreZ : ∀ c : RAMCfg numRegs,
      FramePre w enc ρ offs hb dst room T c ∧ exprFitsW w enc (.foldrB K l z f) ρ →
      FramePre w enc ρ offs hb dst room (tz ρ) c ∧ exprFitsW w enc z ρ :=
    fun c h => ⟨FramePre.mono_head h.1 (by omega), h.2.2.2.1⟩
  have hZ' := hgZ.mono
    (Pre' := fun c => c.pc = o ∧
      (FramePre w enc ρ offs hb dst room T c ∧ exprFitsW w enc (.foldrB K l z f) ρ))
    (fun c h => ⟨h.1, hPreZ c h.2⟩) (fun _ _ _ h => h) le_rfl
  have hTz' := (hTz ρ hb (spec := spec)).mono (fun c _ h => hPreZ c h) (fun _ _ _ => le_rfl)
  let PreMid := fun c₁ : RAMCfg numRegs =>
    FramePre w enc ρ offs hb dst room (tl ρ + H) c₁ ∧
    Repr w enc hb (c₁.data.regs regHp) c₁.data.mem u z0
      (c₁.data.mem (c₁.data.regs regFp + dst)) ∧
    exprFitsW w enc (.foldrB K l z f) ρ
  have hPreL : ∀ c₁ : RAMCfg numRegs, PreMid c₁ →
      FramePre w enc ρ offs hb (dst + 1) (room - 1) (tl ρ) c₁ ∧ exprFitsW w enc l ρ :=
    fun c₁ h => ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1)
      h.1 (Mid.refl dst room c₁) (Nat.zero_le _) (by omega) (by omega)) (by omega), h.2.2.2.1⟩
  have hL' := hgL.mono (Pre' := fun c₁ => c₁.pc = o + lz ∧ PreMid c₁)
    (fun c₁ h => ⟨h.1, hPreL c₁ h.2⟩) (fun _ _ _ h => h) le_rfl
  have hTl' := (hTl ρ hb (spec := spec)).mono (fun c₁ _ h => hPreL c₁ h) (fun _ _ _ => le_rfl)
  let G : t.denote × Nat → RAMCfg numRegs → RAMCfg numRegs :=
    fun y => execs (foldrPost dst) ∘ gF' y.1 (foldrAcc step Ls z0 y.2)
  let gT : RAMCfg numRegs → RAMCfg numRegs := foldrG K dst (o + lz + ll) lf Ls G
  have hbr0' : p[(o + lz + ll) + 9]? =
      some (.branch (.lt r12 r6) ((o + lz + ll) + (lf + 38))) := by
    have heq : (o + lz + ll) + (lf + 38) = o + lz + ll + lf + 38 := by omega
    rwa [heq]
  have hbr1' : p[(o + lz + ll) + 22 + (lf + 15)]? =
      some (.branch (.lt r10 r11) ((o + lz + ll) + 22)) := by
    have heq : (o + lz + ll) + 22 + (lf + 15) = o + lz + ll + lf + 37 := by omega
    rwa [heq]
  let PreTail := fun c₂ : RAMCfg numRegs =>
    FCtx (w := w) (enc := enc) ρ offs t u hb dst room K H c₂ L Ls z0 step tf' ∧
    (∀ x ∈ Ls, ValFitsW w enc t x) ∧ ValFitsW w enc u z0 ∧
    (∀ j x, Ls[j]? = some x →
      exprFitsW w enc f (.cons x (.cons ((Ls.drop (j + 1)).foldr step z0) ρ)))
  have hTail : BlockSpec (spec := spec) w M p ((o + lz) + ll) (lf + 38) PreTail
      (fun c₂ c' => c' = gT c₂ ∧ c'.queries = c₂.queries ∧
        FrameDiscipline w enc u hb dst room H c₂ (Ls.foldr step z0) c')
      H (fun c₂ => pure (some (gT c₂))) := by
    refine blockSpec_pointwise (fun c₂ _ hpre => ?_)
    exact (foldr_tail f ρ offs hb dst room K H L Ls z0 tf'
      (o + lz + ll) lf gF' hgF' hE hbr0' hFP hFB hbrF hInit hPost hbr1' c₂
      hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2).mono (fun _ h => h)
      (by rintro c c' ⟨-, rfl⟩ ⟨hpc, h1, h2⟩; exact ⟨hpc, h1, h2⟩) le_rfl
  have hTailT : BlockExitsTouched (spec := spec) w M p ((o + lz) + ll) (lf + 38) PreTail
      (fun c₂ => c₂.data.regs regHp + H) :=
    blockExitsTouched_of_det hTail fun c₂ hpc₂ hpre =>
      foldrG_touchedBelow f ρ offs hb dst room K (o + lz + ll) lf (c₂.data.regs regHp + H)
        L Ls z0 tf' gF' hgF' (fun x acc => hTf (.cons x (.cons acc ρ)) hb (spec := spec))
        hFB hbrF c₂ hpc₂ hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2 le_rfl
  have hLTail : BlockExitsTouched (spec := spec) w M p (o + lz) (ll + (lf + 38)) PreMid
      (fun c₁ => c₁.data.regs regHp + (tl ρ + H)) := by
    refine blockExitsTouched_seq_of_left hL' hTl' hTailT (fun _ _ _ => by omega) ?_
    rintro c₁ c₂ _ ⟨hF₁, hrZ₀, hK, hfl, hfz, hff⟩ _ ⟨rfl, -, hdL⟩
    have hmL_sub : Mid (dst + 1) (room - 1) (tl ρ) c₁ (gL c₁) := Mid.ofDisc hdL
    have hmL : Mid dst room (tl ρ) c₁ (gL c₁) :=
      hmL_sub.widen (dst := dst) (room := room) (by omega) (by omega)
    have hF₂ : FramePre w enc ρ offs hb dst room H (gL c₁) :=
      FramePre.mono_head (pre_of_mid hF₁ hmL (by omega) le_rfl le_rfl) (by omega)
    have hrZ₁ : Repr w enc hb ((gL c₁).data.regs regHp) (gL c₁).data.mem u z0
        ((gL c₁).data.mem ((gL c₁).data.regs regFp + dst)) :=
      repr_keep (j := dst) (dst' := dst + 1) (by omega)
        (by have := hF₁.2.2.2.1; omega)
        (by have := hF₁.2.2.2.2.1; omega) hmL_sub hrZ₀
    have hvL := exprFitsW_val w enc l ρ hF₁.2.2.2.2.2.2 hfl
    have hvZ := exprFitsW_val w enc z ρ hF₁.2.2.2.2.2.2 hfz
    have hhpL : (gL c₁).data.regs regHp ≤ c₁.data.regs regHp + tl ρ := hdL.2.2.1
    exact ⟨⟨⟨hroom, hF₂, hrZ₁, disc_repr hdL, hK, rfl, le_rfl⟩,
      fun x hx => hvL.2 x (List.mem_of_mem_take hx), hvZ, hff⟩, by omega⟩
  have hAll : BlockExitsTouched (spec := spec) w M p o (lz + (ll + (lf + 38)))
      (fun c => FramePre w enc ρ offs hb dst room T c ∧ exprFitsW w enc (.foldrB K l z f) ρ)
      (fun c => c.data.regs regHp + T) := by
    refine blockExitsTouched_seq_of_left hZ' hTz' hLTail (fun _ _ _ => by dsimp only [T]; omega) ?_
    rintro c c₁ _ ⟨hF0, hfit⟩ _ ⟨rfl, -, hdZ⟩
    have hmZ : Mid dst room (tz ρ) c (gZ c) := Mid.ofDisc hdZ
    have hF₁ : FramePre w enc ρ offs hb dst room (tl ρ + H) (gZ c) :=
      FramePre.mono_head (pre_of_mid hF0 hmZ (by omega) le_rfl le_rfl) (by omega)
    have hhpZ : (gZ c).data.regs regHp ≤ c.data.regs regHp + tz ρ := hdZ.2.2.1
    exact ⟨⟨hF₁, disc_repr hdZ, hfit⟩, by dsimp only [T]; omega⟩
  have heq_len : lz + (ll + (lf + 38)) = ll + lz + lf + 38 := by omega
  rw [heq_len] at hAll
  exact hAll.toBlockTouched

theorem ExprOKT_foldrB {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (z : Expr O Γ u) (f : Expr O (t :: u :: Γ) u) (offs : Slots) (dst room o lz ll lf : Nat)
    (tz tl : Env Γ → Nat) (tf : Env (t :: u :: Γ) → Nat) (hroom : 5 ≤ room)
    (hz : ExprOKT w M enc p o lz z offs dst room tz)
    (hl : ExprOKT w M enc p (o + lz) ll l offs (dst + 1) (room - 1) tl)
    (hf : ExprOKT w M enc p (o + lz + ll + 22) lf f ((dst + 3) :: dst :: offs) (dst + 4)
      (room - 4) tf)
    (hE : BlockAt p (o + lz + ll) (foldrEntry K dst))
    (hbr0 : p[o + lz + ll + 9]? = some (.branch (.lt r12 r6) (o + lz + ll + lf + 38)))
    (hFP : BlockAt p (o + lz + ll + 10) foldrFillPre)
    (hFB : BlockAt p (o + lz + ll + 13) fillBody)
    (hbrF : p[o + lz + ll + 18]? = some (.branch (.lt regHp r12) (o + lz + ll + 13)))
    (hInit : BlockAt p (o + lz + ll + 19) initDW)
    (hPost : BlockAt p (o + lz + ll + 22 + lf) (foldrPost dst))
    (hbr1 : p[o + lz + ll + lf + 37]? = some (.branch (.lt r10 r11) (o + lz + ll + 22))) :
    ExprOKT w M enc p o (ll + lz + lf + 38) (.foldrB K l z f) offs dst room
      (fun ρ => tz ρ + tl ρ +
        foldrT (fun x acc => f.eval (.cons x (.cons acc ρ)))
          (fun x acc => tf (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ)) :=
  ⟨ExprOK_foldrB K l z f offs dst room o lz ll lf tz tl tf hroom hz.1 hl.1 hf.1 hE hbr0 hFP hFB
      hbrF hInit hPost hbr1,
    ExprTouched_foldrB K l z f offs dst room o lz ll lf tz tl tf hroom hz.1 hz.2 hl.1 hl.2 hf.1
      hf.2 hE hbr0 hFP hFB hbrF hInit hPost hbr1⟩

/-- `GenOKT` counterpart of `ListMap.gen_foldrB` (`22 ≤ B`). -/
theorem gen_foldrB_OKT {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (z : Expr O Γ u) (f : Expr O (t :: u :: Γ) u) {gl gz gf : Gen} {ll rl lz rz lf rf : Nat}
    {Xl Xz : Env Γ → Nat} {Xf : Env (t :: u :: Γ) → Nat}
    (hl : GenOKT w M enc B gl ll rl Xl l) (hz : GenOKT w M enc B gz lz rz Xz z)
    (hf : GenOKT w M enc B gf lf rf Xf f) (hB22 : 22 ≤ B) :
    GenOKT w M enc B (codeFoldrB K gl ll gz lz gf lf) (foldrBLen K ll lz lf)
      (foldrBReq K rl rz rf)
      (fun ρ => Xl ρ + Xz ρ + foldrX (fun x acc => f.eval (.cons x (.cons acc ρ)))
        (fun x acc => Xf (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ))
      (Expr.foldrB K l z f) := by
  obtain ⟨hlL, tL, hbL, okL⟩ := hl
  obtain ⟨hlZ, tZ, hbZ, okZ⟩ := hz
  obtain ⟨hlF, tF, hbF, okF⟩ := hf
  refine ⟨codeFoldrB_length K hlL hlZ hlF,
    fun ρ => tZ ρ + tL ρ + foldrT (fun x acc => f.eval (.cons x (.cons acc ρ)))
      (fun x acc => tF (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ),
    fun ρ => ?_, ?_⟩
  · simp only [foldrT, Expr.cost]
    set step := fun x acc => f.eval (.cons x (.cons acc ρ))
    set Ls := (l.eval ρ).take K
    have hfx : foldrX step (fun x acc => tF (.cons x (.cons acc ρ)) + 22) Ls (z.eval ρ) ≤
        (B * f.cost + 22) * Ls.length +
          foldrX step (fun x acc => Xf (.cons x (.cons acc ρ))) Ls (z.eval ρ) :=
      foldrX_le_linear step (fun x acc => by have := hbF (.cons x (.cons acc ρ)); omega)
        Ls (z.eval ρ)
    have hlen : Ls.length ≤ K := List.length_take_le K (l.eval ρ)
    have hstep : B * f.cost + 22 ≤ B * (f.cost + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have hprod : (B * f.cost + 22) * Ls.length ≤ B * (K * (f.cost + 1)) := by
      calc (B * f.cost + 22) * Ls.length
          ≤ (B * (f.cost + 1)) * K := Nat.mul_le_mul hstep hlen
        _ = B * (K * (f.cost + 1)) := by rw [Nat.mul_comm _ K, Nat.mul_left_comm]
    have hmul : B * (l.cost + z.cost + K * (f.cost + 1) + 1) =
        B * l.cost + B * z.cost + B * (K * (f.cost + 1)) + B := by
      simp only [Nat.mul_add, Nat.mul_one]
    have := hbL ρ; have := hbZ ρ
    omega
  intro p offs dst room o hr hblk
  simp only [foldrBReq] at hr
  obtain ⟨hZ, hL, hE, hbr0, hFP, hFB, hbrF, hInit, hF, hPost, hbr1⟩ :=
    codeFoldrB_pieces hlL hlZ hlF hblk
  exact ExprOKT_foldrB K l z f offs dst room o lz ll lf tZ tL tF (by omega)
    (okZ p offs dst room o (by omega) hZ)
    (okL p offs (dst + 1) (room - 1) (o + lz) (by omega) hL)
    (okF p ((dst + 3) :: dst :: offs) (dst + 4) (room - 4) (o + lz + ll + 22) (by omega) hF)
    hE hbr0 hFP hFB hbrF hInit hPost hbr1

theorem foldrB_okT {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (z : Expr O Γ u) (f : Expr O (t :: u :: Γ) u) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat)
    (gz : Gen) (lz rz : Nat) (Xz : Env Γ → Nat) (gf : Gen) (lf rf : Nat)
    (Xf : Env (t :: u :: Γ) → Nat)
    (hl : GenOKT w M enc 28 gl ll rl Xl l) (hz : GenOKT w M enc 28 gz lz rz Xz z)
    (hf : GenOKT w M enc 28 gf lf rf Xf f) :
    GenOKT w M enc 28 (codeFoldrB K gl ll gz lz gf lf) (foldrBLen K ll lz lf)
      (foldrBReq K rl rz rf)
      (fun ρ => Xl ρ + Xz ρ + foldrX (fun x acc => f.eval (.cons x (.cons acc ρ)))
        (fun x acc => Xf (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ))
      (Expr.foldrB K l z f) :=
  gen_foldrB_OKT K l z f hl hz hf (by omega)

theorem foldrB_ok35T {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (z : Expr O Γ u) (f : Expr O (t :: u :: Γ) u) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat)
    (gz : Gen) (lz rz : Nat) (Xz : Env Γ → Nat) (gf : Gen) (lf rf : Nat)
    (Xf : Env (t :: u :: Γ) → Nat)
    (hl : GenOKT w M enc 35 gl ll rl Xl l) (hz : GenOKT w M enc 35 gz lz rz Xz z)
    (hf : GenOKT w M enc 35 gf lf rf Xf f) :
    GenOKT w M enc 35 (codeFoldrB K gl ll gz lz gf lf) (foldrBLen K ll lz lf)
      (foldrBReq K rl rz rf)
      (fun ρ => Xl ρ + Xz ρ + foldrX (fun x acc => f.eval (.cons x (.cons acc ρ)))
        (fun x acc => Xf (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ))
      (Expr.foldrB K l z f) :=
  gen_foldrB_OKT K l z f hl hz hf (by omega)

end FoldrTouched

/-! ## 6. `LoopBaseExt` (`loopBase O`) `ExtOKOnT` assembly -/

/-- `ExtOKOnT (fun _ => False) w M enc B (loopBase O)` at `28 ≤ B`, given `findB` and `anyB`
touched generators (discharges `mapB_ok`, `foldrB_ok`, and vacuous `op_ok`). -/
theorem loopBase_extOKOnT_of_search {S : Sig} {O : Ops S} {w B : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} (hB : 28 ≤ B)
    (hFindB : ∀ {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
      (q : Expr O (t :: Γ) .bool) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gq : Gen)
      (lq rq : Nat) (Xq : Env (t :: Γ) → Nat),
      GenOKT w M enc B gl ll rl Xl l → GenOKT w M enc B gq lq rq Xq q →
      GenOKT w M enc B ((loopBase O).findB K gl ll gq lq) ((loopBase O).findBLen K ll lq)
        ((loopBase O).findBReq K rl rq)
        (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.findB K l q))
    (hAnyB : ∀ {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
      (q : Expr O (t :: Γ) .bool) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gq : Gen)
      (lq rq : Nat) (Xq : Env (t :: Γ) → Nat),
      GenOKT w M enc B gl ll rl Xl l → GenOKT w M enc B gq lq rq Xq q →
      GenOKT w M enc B ((loopBase O).anyB K gl ll gq lq) ((loopBase O).anyBLen K ll lq)
        ((loopBase O).anyBReq K rl rq)
        (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.anyB K l q)) :
    ExtOKOnT (fun _ => False) w M enc B (loopBase O) where
  findB_ok := hFindB
  anyB_ok := hAnyB
  mapB_ok K l f _ _ _ _ _ _ _ _ hl hf := gen_mapB_OKT K l f hl hf hB
  foldrB_ok K l z f _ _ _ _ _ _ _ _ _ _ _ _ hl hz hf := gen_foldrB_OKT K l z f hl hz hf (by omega)
  op_ok _ _ _ _ _ _ h := False.elim h

end Computational.Proofs.WordRAM.Compile.Touched.Templates.LoopAndListLoops
