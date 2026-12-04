/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Defs
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainExecParse1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.MainExecParse2
import GeneratedLean.CliAtoms

/-!
# `libsignal-cli` `main` Stack Frame & Shared Return Epilogues (`Cli.MainExecParse3`)

Proves:
1. `split_frame_1152` and `ptsTo_u64_to_uninit8` stack-slot decomposition helpers,
2. `main_ret_exit_epilogue` (`mainAtom + 0xb70 .. +0xba4`): shared return epilogue freeing
   `MainCstrBufOwn` (`x19`/`x24`), restoring `readSavedFrame rb0`, freeing the 1,248-byte stack
   frame, and returning `w0 = w26` to `rb0.x30`,
3. `main_free_strvec_exit2` (`mainAtom + 0xb58 .. +0xba4`): early exit-`2` cleanup freeing
   `MainStrVecOwn` (`x20`/`x23`) and chaining into `main_ret_exit_epilogue` in
   [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecParse3

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails CodeAtomLoaded MachineRegs StackBelow
  CalleeSavedPreserved Reaches ptsTo ptsToUninit regsOwn
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (
  MallocngIface freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30
)
open VerifiedLibraries.Mallocng.Pure (freePhysRefund)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (cliAllLoadedCtx_to_hrm)
open LibsignalBinary.Proofs.Cli.IoDefs (
  readSavedFrame reaches_inspect_regs reaches_bupd_focus
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append
)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  MainCalleeDeps MainSimdPreserved mainSimdPreserved_trans
  mainSimdPreserved_of_cs mainStackNeed
)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (
  MainCstrBufOwn MainStrVecOwn mainCstrBufOwn_dealloc mainStrVecOwn_dealloc
)
open LibsignalBinary.Proofs.Cli.MainExecParse2 (mainSimdPreserved_step)
open LibsignalBinary.Generated.Cli (mainAtom)

attribute [local simp]
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append

/-! ## 1. Shared Stack-Uninit & Arithmetic Helpers -/

@[expose] def mainStackRem {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rstk : Nat) : Nat :=
  16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed + rstk

theorem spF_props {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rstk : Nat) {sp0 : BitVec 64}
    (hal : sp0.toNat % 16 = 0) (hbnd : mainStackNeed m rstk ≤ sp0.toNat) :
    (sp0 - 1248#64).toNat = sp0.toNat - 1248 ∧
    (sp0 - 1248#64).toNat % 16 = 0 ∧
    16384 ≤ (sp0 - 1248#64).toNat ∧
    (sp0 - 1248#64) ≠ 0#64 ∧
    (sp0 - 1248#64).toNat + 1152 ≤ 2 ^ 64 := by
  have h1248 : 1248#64 ≤ sp0 := by
    rw [BitVec.le_def]; change 1248 ≤ sp0.toNat; dsimp [mainStackNeed] at hbnd; omega
  have hsub : (sp0 - 1248#64).toNat = sp0.toNat - 1248 := by
    rw [BitVec.toNat_sub_of_le h1248]; rfl
  have hlt := sp0.isLt
  dsimp [mainStackNeed] at hbnd
  refine ⟨hsub, by omega, by omega, fun h0 => ?_, by omega⟩
  have hz : (sp0 - 1248#64).toNat = 0 := by rw [h0]; rfl
  omega

theorem ptsTo_u64_to_uninit8 (addr w : BitVec 64) :
    ptsTo addr .full (leBytes64 w) ⊢ |==> ptsToUninit addr 8 := by
  have hlen : (leBytes64 w).length = 8 := rfl
  rw [← hlen]
  sep_frame

theorem split_frame_1152 (spF : BitVec 64) (_h : spF.toNat + 1152 ≤ 2 ^ 64) :
    ptsToUninit spF 1152 =
      (ptsToUninit spF 8 ∗
        ptsToUninit (spF + 8#64) 432 ∗
        ptsToUninit (spF + 0x1b8#64) 24 ∗
        ptsToUninit (spF + 0x1d0#64) 320 ∗
        ptsToUninit (spF + 0x310#64) 24 ∗
        ptsToUninit (spF + 0x328#64) 344) := by
  have s1 := Carbon.ptsToUninit_add (addr := spF) (m := 8) (n := 1144) (by decide)
  have s2 := Carbon.ptsToUninit_add (addr := spF + 8#64) (m := 432) (n := 712) (by decide)
  have a2 : (spF + 8#64) + BitVec.ofNat 64 432 = spF + 0x1b8#64 := by rw [BitVec.add_assoc]; rfl
  have s3 := Carbon.ptsToUninit_add (addr := spF + 0x1b8#64) (m := 24) (n := 688) (by decide)
  have a3 : (spF + 0x1b8#64) + BitVec.ofNat 64 24 = spF + 0x1d0#64 := by rw [BitVec.add_assoc]; rfl
  have s4 := Carbon.ptsToUninit_add (addr := spF + 0x1d0#64) (m := 320) (n := 368) (by decide)
  have a4 : (spF + 0x1d0#64) + BitVec.ofNat 64 320 = spF + 0x310#64 := by rw [BitVec.add_assoc]; rfl
  have s5 := Carbon.ptsToUninit_add (addr := spF + 0x310#64) (m := 24) (n := 344) (by decide)
  have a5 : (spF + 0x310#64) + BitVec.ofNat 64 24 = spF + 0x328#64 := by rw [BitVec.add_assoc]; rfl
  rw [s1, s2, a2, s3, a3, s4, a4, s5, a5]

/-! ## 2. Shared Return Epilogues (`+0xb70` & `+0xb58`) -/

theorem main_ret_exit_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv}
    (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {cstrBufPtr : BitVec 64} {exitCode32 : BitVec 32}
    {pairs : List (BitVec 64 × List (BitVec 8))} {pa sa : Nat}
    {rest : SepProp} {postRes : MachineRegs → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : mainStackNeed m rstk ≤ rb0.sp.toNat)
    (hn_le : pairs.length ≤ 2048)
    (hsp : rb.sp = rb0.sp - 1248#64) (h19 : rb.x19 = cstrBufPtr)
    (h24 : rb.x24 = BitVec.ofNat 64 pairs.length) (h26 : rb.x26.truncate 32 = exitCode32)
    (hsimd : MainSimdPreserved rb0 rb)
    (hpost : ∀ (pa' : Nat) (rb' : MachineRegs),
      pa ≤ pa' → rb'.x0 = exitCode32.zeroExtend 64 → (m.Heap pa' sa ∗ rest) ⊢ postRes rb') :
    Reaches onExit (pl.atomAddr mainAtom.id + 0xb70#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
        ptsToUninit (rb0.sp - 1248#64) 1152 ∗ readSavedFrame rb0 ∗
        MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa ∗ rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ Carbon.sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb') := by
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl :=
    Entails.trans (cliAllLoadedCtx_to_hrm deps.loadedCtx)
      (by unfold CliHrmLoadedCtx CliLoadedCtx; sep_cancel)
  have hven_b80 := deps.placement.hrm.no_veneers mainAtom.id 0xb80
  obtain ⟨_, hspF_al, _, _, _⟩ := spF_props m rstk hsp0_al hsp0_bnd
  have h96_le : 96#64 ≤ rb0.sp := by
    rw [BitVec.le_def]; change 96 ≤ rb0.sp.toNat; dsimp [mainStackNeed] at hsp0_bnd; omega
  have h96_sub : (rb0.sp - 96#64).toNat = rb0.sp.toNat - 96 := by
    rw [BitVec.toNat_sub_of_le h96_le]; rfl
  have hsp96_al : (rb0.sp - 96#64).toNat % 16 = 0 := by omega
  have hsp_add1152 : (rb0.sp - 1248#64) + 0x480#64 = rb0.sp - 96#64 := by bv_omega
  have hsp_sub1152 : (rb0.sp - 96#64) - 1152#64 = rb0.sp - 1248#64 := by bv_omega
  have hstk_eq2 : 96 + (1152 + mainStackRem m rstk) = mainStackNeed m rstk := by
    dsimp [mainStackRem, mainStackNeed]; omega
  have hret_b84 : ∀ (pa' : Nat) (rbE : MachineRegs),
      pa ≤ pa' → rbE.sp = rb0.sp - 1248#64 → rbE.x26.truncate 32 = exitCode32 →
      MainSimdPreserved rb0 rbE →
      Reaches onExit (pl.atomAddr mainAtom.id + 0xb84#64)
        (ctx ∗ regsOwn rbE ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
          ptsToUninit (rb0.sp - 1248#64) 1152 ∗ readSavedFrame rb0 ∗ m.Heap pa' sa ∗ rest)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ Carbon.sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb') := by
    intro pa' rbE hpa_le hspE h26E hsimdE
    have hrbE_eq : rbE = { rbE with sp := rb0.sp - 1248#64 } := by
      cases rbE; dsimp only at hspE; subst hspE; rfl
    rw [show regsOwn rbE = regsOwn _ from congrArg regsOwn hrbE_eq]; clear hrbE_eq
    sym_steps 2
    rw [hsp_add1152, ← hsp_sub1152]
    refine reaches_inspect_regs fun rbMid hrbMid => ?_
    have h96_bnd : 1152 ≤ (rb0.sp - 96#64).toNat := by dsimp [mainStackNeed] at hsp0_bnd; omega
    have hfree1 : (StackBelow ((rb0.sp - 96#64) - 1152#64) (mainStackRem m rstk) ∗
        ptsToUninit ((rb0.sp - 96#64) - 1152#64) 1152) =
        StackBelow (rb0.sp - 96#64) (mainStackRem m rstk + 1152) :=
      Carbon.stackBelow_free_uninit (sp := rb0.sp - 96#64) (rem := mainStackRem m rstk)
        (frame := 1152) h96_bnd
    have h1152_comm : mainStackRem m rstk + 1152 = 1152 + mainStackRem m rstk := Nat.add_comm _ _
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn rbMid ∗ StackBelow (rb0.sp - 96#64) (1152 + mainStackRem m rstk) ∗
        readSavedFrame rb0 ∗ m.Heap pa' sa ∗ rest)
      (by rw [← h1152_comm, ← hfree1]; sep_perm) ?_
    rw [hrbMid]
    dsimp only [readSavedFrame]
    sym_steps 6
    refine reaches_inspect_regs fun rbFin hrbFin => ?_
    have hx0_fin : rbFin.x0 = exitCode32.zeroExtend 64 := by
      rw [hrbFin]; dsimp only; rw [h26E]
      apply BitVec.eq_of_toNat_eq; simp
    have hframe96_uninit :
        (ptsTo (rb0.sp - 96#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo ((rb0.sp - 96#64) + 16#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
          ptsTo ((rb0.sp - 96#64) + 32#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
          ptsTo ((rb0.sp - 96#64) + 48#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
          ptsTo ((rb0.sp - 96#64) + 64#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
          ptsTo ((rb0.sp - 96#64) + 80#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
        |==> ptsToUninit (rb0.sp - 96#64) 96 := by
      have u1 := Carbon.ptsToUninit_add (addr := rb0.sp - 96#64) (m := 16) (n := 80) (by decide)
      have u2 := Carbon.ptsToUninit_add (addr := (rb0.sp - 96#64) + 16#64) (m := 16) (n := 64) (by decide)
      have u3 := Carbon.ptsToUninit_add (addr := (rb0.sp - 96#64) + 32#64) (m := 16) (n := 48) (by decide)
      have u4 := Carbon.ptsToUninit_add (addr := (rb0.sp - 96#64) + 48#64) (m := 16) (n := 32) (by decide)
      have u5 := Carbon.ptsToUninit_add (addr := (rb0.sp - 96#64) + 64#64) (m := 16) (n := 16) (by decide)
      have a2 : ((rb0.sp - 96#64) + 16#64) + BitVec.ofNat 64 16 = (rb0.sp - 96#64) + 32#64 := by rw [BitVec.add_assoc]; rfl
      have a3 : ((rb0.sp - 96#64) + 32#64) + BitVec.ofNat 64 16 = (rb0.sp - 96#64) + 48#64 := by rw [BitVec.add_assoc]; rfl
      have a4 : ((rb0.sp - 96#64) + 48#64) + BitVec.ofNat 64 16 = (rb0.sp - 96#64) + 64#64 := by rw [BitVec.add_assoc]; rfl
      have a5 : ((rb0.sp - 96#64) + 64#64) + BitVec.ofNat 64 16 = (rb0.sp - 96#64) + 80#64 := by rw [BitVec.add_assoc]; rfl
      rw [u1, u2, a2, u3, a3, u4, a4, u5, a5]
      change _ ⊢ |==> (ptsToUninit _ (leBytes64 rb0.x29 ++ leBytes64 rb0.x30).length ∗
        (ptsToUninit _ (leBytes64 rb0.x28 ++ leBytes64 rb0.x27).length ∗
          (ptsToUninit _ (leBytes64 rb0.x26 ++ leBytes64 rb0.x25).length ∗
            (ptsToUninit _ (leBytes64 rb0.x24 ++ leBytes64 rb0.x23).length ∗
              (ptsToUninit _ (leBytes64 rb0.x22 ++ leBytes64 rb0.x21).length ∗
                ptsToUninit _ (leBytes64 rb0.x20 ++ leBytes64 rb0.x19).length)))))
      sep_frame
    have hfree2 : (StackBelow (rb0.sp - 96#64) (1152 + mainStackRem m rstk) ∗
        ptsToUninit (rb0.sp - 96#64) 96) = StackBelow rb0.sp (mainStackNeed m rstk) := by
      have h := Carbon.stackBelow_free_uninit (sp := rb0.sp) (rem := 1152 + mainStackRem m rstk)
        (frame := 96) (by dsimp [mainStackNeed] at hsp0_bnd; omega)
      have hc : (1152 + mainStackRem m rstk) + 96 = mainStackNeed m rstk := by
        dsimp [mainStackRem, mainStackNeed]; omega
      rw [hc] at h; exact h
    refine reaches_bupd_focus hframe96_uninit (by sep_frame; exact Entails.rfl)
      (postTarget := ctx ∗ regsOwn rbFin ∗ StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rbFin)
      (by
        refine Entails.trans
          (Q := ctx ∗ regsOwn rbFin ∗ StackBelow rb0.sp (mainStackNeed m rstk) ∗
            (m.Heap pa' sa ∗ rest))
          (by rw [← hfree2]; sep_perm) ?_
        exact Carbon.sepConj_mono Entails.rfl
          (Carbon.sepConj_mono Entails.rfl
            (Carbon.sepConj_mono Entails.rfl (hpost pa' rbFin hpa_le hx0_fin)))) ?_
    have ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩ := hsimdE
    rw [hrbFin]
    sym_ret
  let rb1 : MachineRegs := { rb with
      sp := rb0.sp - 1248#64, x19 := cstrBufPtr, x24 := BitVec.ofNat 64 pairs.length }
  have hrb_eq : rb = rb1 := by
    cases rb; dsimp only at hsp h19 h24; subst hsp h19 h24; rfl
  rw [show regsOwn rb = regsOwn rb1 from congrArg regsOwn hrb_eq]; clear hrb_eq
  sym_branch hbr_z
  · have hnil : pairs = [] := by
      simp only [beq_iff_eq] at hbr_z
      have htn := congrArg BitVec.toNat hbr_z
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn
      exact List.eq_nil_of_length_eq_zero htn
    subst hnil
    unfold MainCstrBufOwn
    simp only [List.isEmpty_nil, ↓reduceIte]
    refine reaches_inspect_regs fun rbNil hrbNil => ?_
    refine Reaches.mono_pre
      (P' := ⌜cstrBufPtr = 8#64⌝ ∗
        (ctx ∗ regsOwn rbNil ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
          ptsToUninit (rb0.sp - 1248#64) 1152 ∗ readSavedFrame rb0 ∗ m.Heap pa sa ∗ rest))
      (by sep_perm) (Reaches.pure_left fun _ => ?_)
    exact hret_b84 pa rbNil (Nat.le_refl pa) (by rw [hrbNil])
      (by rw [hrbNil]; exact h26) (by rw [hrbNil]; exact hsimd)
  · have hne_nil : pairs.isEmpty = false := by
      cases hp : pairs with
      | nil => exfalso; rw [hp] at hbr_z; simp at hbr_z
      | cons _ _ => rfl
    refine reaches_inspect_regs fun rbNe hrbNe => ?_
    refine reaches_bupd_focus (mainCstrBufOwn_dealloc m.Block hne_nil)
      (by sep_frame; exact Entails.rfl)
      (postTarget := ⌜cstrBufPtr ≠ 0#64⌝ ∗
        (ctx ∗ regsOwn rbNe ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
          ptsToUninit (rb0.sp - 1248#64) 1152 ∗ readSavedFrame rb0 ∗
          ptsToUninit cstrBufPtr (16 * pairs.length) ∗
          m.Block cstrBufPtr (16 * pairs.length) ∗ m.Heap pa sa ∗ rest))
      (by sep_perm) (Reaches.pure_left fun hcstr_nz => ?_)
    rw [hrbNe]
    have hfree_stk : m.freeStackNeed ≤ mainStackRem m rstk := by dsimp [mainStackRem]; omega
    sym_steps 3
    sym_call (deps.runtime.rust_dealloc_block_ok m cstrBufPtr (16 * pairs.length) pa sa
      deps.runtimeCtx deps.mallocCtx)
    have hsimd_ret : MainSimdPreserved rb0 rb_ret := mainSimdPreserved_step hsimd hcs
    clear hcs
    refine reaches_inspect_regs fun rbAfter hrbAfter => ?_
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn rbAfter ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
        ptsToUninit (rb0.sp - 1248#64) 1152 ∗ readSavedFrame rb0 ∗
        m.Heap (pa + freePhysRefund (16 * pairs.length)) sa ∗ rest)
      (by sep_perm) ?_
    exact hret_b84 (pa + freePhysRefund (16 * pairs.length)) rbAfter
      (Nat.le_add_right _ _) (by rw [hrbAfter])
      (by rw [hrbAfter]; exact h26)
      (by rw [hrbAfter]; exact hsimd_ret)

theorem main_free_strvec_exit2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv}
    (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {cstrBufPtr strBufPtr : BitVec 64} {strCap : Nat}
    {pairs : List (BitVec 64 × List (BitVec 8))} {pa sa : Nat}
    {rest : SepProp} {postRes : MachineRegs → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : mainStackNeed m rstk ≤ rb0.sp.toNat)
    (hn_le : pairs.length ≤ 2048)
    (hsp : rb.sp = rb0.sp - 1248#64) (h19 : rb.x19 = cstrBufPtr) (h20 : rb.x20 = strBufPtr)
    (h23 : rb.x23 = BitVec.ofNat 64 strCap) (h24 : rb.x24 = BitVec.ofNat 64 pairs.length)
    (hsimd : MainSimdPreserved rb0 rb)
    (hpost : ∀ (pa' : Nat) (rb' : MachineRegs),
      pa ≤ pa' → rb'.x0 = 2#64 → (m.Heap pa' sa ∗ rest) ⊢ postRes rb') :
    Reaches onExit (pl.atomAddr mainAtom.id + 0xb58#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
        ptsToUninit (rb0.sp - 1248#64) 1152 ∗ readSavedFrame rb0 ∗
        MainCstrBufOwn m.Block cstrBufPtr pairs ∗
        MainStrVecOwn m.Block strCap strBufPtr pairs ∗ m.Heap pa sa ∗ rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ Carbon.sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb') := by
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl :=
    Entails.trans (cliAllLoadedCtx_to_hrm deps.loadedCtx)
      (by unfold CliHrmLoadedCtx CliLoadedCtx; sep_cancel)
  have hven_b68 := deps.placement.hrm.no_veneers mainAtom.id 0xb68
  obtain ⟨_, hspF_al, _, _, _⟩ := spF_props m rstk hsp0_al hsp0_bnd
  let rb1 : MachineRegs := { rb with
      sp := rb0.sp - 1248#64, x19 := cstrBufPtr, x20 := strBufPtr,
      x23 := BitVec.ofNat 64 strCap, x24 := BitVec.ofNat 64 pairs.length }
  have hrb_eq : rb = rb1 := by
    cases rb; dsimp only at hsp h19 h20 h23 h24; subst hsp h19 h20 h23 h24; rfl
  rw [show regsOwn rb = regsOwn rb1 from congrArg regsOwn hrb_eq]; clear hrb_eq
  cases hp : pairs with
  | nil =>
    unfold MainStrVecOwn
    simp only [List.isEmpty_nil, ↓reduceIte]
    refine Reaches.mono_pre
      (P' := ⌜strCap = 0 ∧ strBufPtr = 8#64⌝ ∗
        (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
          ptsToUninit (rb0.sp - 1248#64) 1152 ∗ readSavedFrame rb0 ∗
          MainCstrBufOwn m.Block cstrBufPtr [] ∗ m.Heap pa sa ∗ rest))
      (by sep_perm) (Reaches.pure_left fun ⟨hcap0, _⟩ => ?_)
    subst hcap0
    dsimp only [rb1]
    sym_branch hbr_z
    sym_steps 1
    refine reaches_inspect_regs fun rbB70 hrbB70 => ?_
    exact main_ret_exit_epilogue (exitCode32 := 2#32) deps hsp0_al hsp0_bnd (by simp)
      (by rw [hrbB70]) (by rw [hrbB70]) (by rw [hrbB70, hp])
      (by rw [hrbB70]; rfl) (by rw [hrbB70]; exact hsimd) hpost
  | cons p0 restPairs =>
    have hne : (p0 :: restPairs).isEmpty = false := rfl
    refine reaches_bupd_focus (mainStrVecOwn_dealloc m.Block hne)
      (by sep_frame; exact Entails.rfl)
      (postTarget := ⌜strBufPtr ≠ 0#64 ∧ 4 ≤ strCap ∧ strCap ≤ 4096⌝ ∗
        (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
          ptsToUninit (rb0.sp - 1248#64) 1152 ∗ readSavedFrame rb0 ∗
          MainCstrBufOwn m.Block cstrBufPtr (p0 :: restPairs) ∗
          ptsToUninit strBufPtr (16 * strCap) ∗
          m.Block strBufPtr (16 * strCap) ∗ m.Heap pa sa ∗ rest))
      (by sep_perm) (Reaches.pure_left fun ⟨hstr_nz, hcap4, hcap4096⟩ => ?_)
    dsimp only [rb1]
    sym_branch hbr_z
    · exfalso
      simp only [beq_iff_eq] at hbr_z
      have htn := congrArg BitVec.toNat hbr_z
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          show (0#64 : BitVec 64).toNat = 0 from rfl] at htn
      omega
    · have hfree_stk : m.freeStackNeed ≤ mainStackRem m rstk := by dsimp [mainStackRem]; omega
      sym_steps 3
      sym_call (deps.runtime.rust_dealloc_block_ok m strBufPtr (16 * strCap) pa sa
        deps.runtimeCtx deps.mallocCtx)
      have hsimd_ret : MainSimdPreserved rb0 rb_ret := mainSimdPreserved_step hsimd hcs
      clear hcs
      sym_steps 1
      refine reaches_inspect_regs fun rbB70 hrbB70 => ?_
      refine Reaches.mono_pre
        (P' := ctx ∗ regsOwn rbB70 ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
          ptsToUninit (rb0.sp - 1248#64) 1152 ∗ readSavedFrame rb0 ∗
          MainCstrBufOwn m.Block cstrBufPtr (p0 :: restPairs) ∗
          m.Heap (pa + freePhysRefund (16 * strCap)) sa ∗ rest)
        (by sep_perm) ?_
      exact main_ret_exit_epilogue (exitCode32 := 2#32) deps hsp0_al hsp0_bnd (hp ▸ hn_le)
        (by rw [hrbB70]) (by rw [hrbB70]) (by rw [hrbB70, hp]) (by rw [hrbB70]; rfl)
        (by rw [hrbB70]; exact hsimd_ret)
        (fun pa' rb' hle hx0 => hpost pa' rb' (Nat.le_trans (Nat.le_add_right _ _) hle) hx0)

end LibsignalBinary.Proofs.Cli.MainExecParse3
