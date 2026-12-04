/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Defs
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainExecParse1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse3 -- proof-setup: allow-public-import
import GeneratedLean.CliAtoms

/-!
# `libsignal-cli` `main` Full `argv` Collection (`Cli.MainExecParse4`)

Verifies `main_collect_args_ok` (`mainAtom + 0x00 .. if n = 2 then +0x2f4 else +0x1b0`) across
`n = 0`, `n = 1`, `n = 2`, and `3 ≤ n ≤ 2048` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecParse4

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails AbiCallOk CodeAtomLoaded MachineRegs StackBelow Reaches
  ptsTo ptsToU64 ptsToUninit regsOwn
  pure_sepConj_intro_left sepConj_mono_left sepConj_elim_left pers_dup
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open LibsignalBinary.Proofs.Runtime.Defs (
  utf8Validate FromUtf8ResultOwn fromUtf8Spec_frameX16 fromUtf8Spec_frameX30
)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (cliAllLoadedCtx_to_hrm)
open LibsignalBinary.Proofs.Cli.IoDefs (
  FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS file_cap_le_max_malloc_req
  mallocPhysCost_le_io_step mallocSlotsCost_le_io_step
  readSavedFrame reaches_inspect_regs reaches_bupd_focus
  ptsTo_leBytes64_pair out24_to_uninit
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append
)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  MainCalleeDeps MainSimdPreserved mainSimdPreserved_refl mainSimdPreserved_trans
  mainSimdPreserved_of_cs mainStackNeed
)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (
  remArgvGrowSteps
  CliArgvCstrsOwn cliArgvCstrsOwn_slice_ptsTo
  sliceDescsBytes sliceDescsBytes_nil
  MainCstrBufOwn MainStrVecOwn
  main_strlen_loop
)
open LibsignalBinary.Proofs.Cli.MainExecParse2 (csRetRegs mainSimdPreserved_step main_push_loop)
open LibsignalBinary.Proofs.Cli.MainExecParse3 (
  mainStackRem spF_props ptsTo_u64_to_uninit8 split_frame_1152
)
open LibsignalBinary.Generated.Cli (mainAtom)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  fromUtf8Spec_frameX16 fromUtf8Spec_frameX30
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append

private theorem step_main_ccmp_44 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded mainAtom pl)
    (hcont : Reaches onExit (pl.atomAddr mainAtom.id + 0x48#64)
      (ctx ∗ regsOwn { rb with pstate :=
        (Carbon.evalCondComparePure (pl.atomAddr mainAtom.id + 0x44#64)
          .W64 true false (.gpr 20#5) 0#64 (.gpr 8#5) 2#4 .EQ rb).2.pstate } ∗ R) post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x44#64) (ctx ∗ regsOwn rb ∗ R) post := by
  let pc := pl.atomAddr mainAtom.id + 0x44#64
  have hw := Entails.trans hcode
    (Carbon.ObjLink.codeAtomLoaded_word_noReloc (off := 0x44)
      (by atom_decide) (by atom_decide) (by atom_decide) (by atom_decide))
  have hpure : (ctx ∗ regsOwn rb ∗ R) ⊢ ⌜pc.toNat % 4 = 0⌝ :=
    Entails.trans (Carbon.sepConj_elim_left ctx _)
      (Entails.trans hw (Carbon.sepConj_elim_left _ _))
  have hcode_at : ctx ⊢ Carbon.codeAt pc (Arm64.leBytes32 0xfa480282#32) := by
    have h := Entails.trans hw (Carbon.sepConj_elim_right _ _)
    rwa [show Arm64.word32OfBytesLE mainAtom.bytes 0x44 = 0xfa480282#32 by atom_decide] at h
  refine Reaches.assert_pure hpure fun halign => ?_
  have hrb_eq :
      (Carbon.evalCondComparePure pc .W64 true false (.gpr 20#5) 0#64 (.gpr 8#5) 2#4 .EQ rb).2 =
      { rb with pstate :=
        (Carbon.evalCondComparePure pc .W64 true false (.gpr 20#5) 0#64 (.gpr 8#5) 2#4 .EQ rb).2.pstate } := by
    dsimp only [Carbon.evalCondComparePure, Carbon.evalAddSubNoCarry,
      Carbon.applyOptPState, MachineRegs.setPState]
    split <;> cases rb <;> rfl
  have hdec : Arm64.decode 0xfa480282#32 =
      some (.condCompareReg .W64 true (.gpr 20#5) (.gpr 8#5) 2#4 .EQ) := by decide
  have hpc_eq :
      (Carbon.evalCondComparePure (pl.atomAddr mainAtom.id + 0x44#64)
        .W64 true false (.gpr 20#5) 0#64 (.gpr 8#5) 2#4 .EQ rb).1 =
      pl.atomAddr mainAtom.id + 0x48#64 := by
    dsimp only [Carbon.evalCondComparePure]; split <;> (rw [BitVec.add_assoc]; rfl)
  refine Reaches.step_pure_in_ctx hcode_at halign hdec
    (by dsimp only [Carbon.evalPureInstr?]) ?_
  dsimp only [pc] at hrb_eq
  rw [hpc_eq, hrb_eq]
  exact hcont

private theorem sliceDescsBytes_head_drop1 {pairs : List (BitVec 64 × List (BitVec 8))}
    (h0 : 0 < pairs.length) :
    sliceDescsBytes pairs =
      leBytes64 pairs[0].1 ++
        (leBytes64 (BitVec.ofNat 64 pairs[0].2.length) ++ sliceDescsBytes (pairs.drop 1)) := by
  rcases pairs with _ | ⟨⟨_, _⟩, _⟩
  · simp at h0
  · simp [sliceDescsBytes]

private theorem sliceDescsBytes_take1 {pairs : List (BitVec 64 × List (BitVec 8))}
    (h0 : 0 < pairs.length) :
    leBytes64 pairs[0].1 ++ leBytes64 (BitVec.ofNat 64 pairs[0].2.length) =
      sliceDescsBytes (pairs.take 1) := by
  rcases pairs with _ | ⟨⟨_, _⟩, _⟩
  · simp at h0
  · simp [sliceDescsBytes]

set_option maxHeartbeats 400000 in
theorem main_collect_args_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv}
    (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {rb0 : MachineRegs} {argv0Ptr : BitVec 64}
    {pairs : List (BitVec 64 × List (BitVec 8))}
    {physAvail slotsAvail : Nat} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : mainStackNeed m rstk ≤ rb0.sp.toNat)
    (hx0 : rb0.x0 = BitVec.ofNat 64 (pairs.length + 1)) (hx1 : rb0.x1 = argv0Ptr)
    (hn_le : pairs.length ≤ 2048)
    (hargv_bnd : (argv0Ptr + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64)
    (hutf8 : ∀ k (hk : k < pairs.length), utf8Validate pairs[k].2 = none)
    (hctx_argv : ctx ⊢ CliArgvCstrsOwn (argv0Ptr + 8#64) pairs)
    (hphys : (2 + remArgvGrowSteps pairs.length 4) * IO_STEP_PHYS ≤ physAvail)
    (hslots : (2 + remArgvGrowSteps pairs.length 4) * IO_STEP_SLOTS ≤ slotsAvail)
    (hk : ∀ (cstrBufPtr strBufPtr : BitVec 64) (strCap pa' sa' : Nat) (rbC : MachineRegs),
      physAvail - (2 + remArgvGrowSteps pairs.length 4) * IO_STEP_PHYS ≤ pa' →
      slotsAvail - (2 + remArgvGrowSteps pairs.length 4) * IO_STEP_SLOTS ≤ sa' →
      rbC.sp = rb0.sp - 1248#64 → rbC.x29 = rb0.sp - 96#64 →
      rbC.x19 = cstrBufPtr → rbC.x20 = strBufPtr →
      rbC.x21 = BitVec.ofNat 64 pairs.length → rbC.x23 = BitVec.ofNat 64 strCap →
      rbC.x24 = BitVec.ofNat 64 pairs.length → MainSimdPreserved rb0 rbC →
      Reaches onExit
        (if pairs.length = 2 then pl.atomAddr mainAtom.id + 0x2f4#64
         else pl.atomAddr mainAtom.id + 0x1b0#64)
        (ctx ∗ regsOwn rbC ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
          ptsToUninit (rb0.sp - 1248#64) 1152 ∗ readSavedFrame rb0 ∗
          MainCstrBufOwn m.Block cstrBufPtr pairs ∗
          MainStrVecOwn m.Block strCap strBufPtr pairs ∗ m.Heap pa' sa' ∗ rest) post) :
    Reaches onExit (pl.atomAddr mainAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (mainStackNeed m rstk) ∗
        m.Heap physAvail slotsAvail ∗ rest) post := by
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl :=
    Entails.trans (cliAllLoadedCtx_to_hrm deps.loadedCtx)
      (by unfold CliHrmLoadedCtx CliLoadedCtx; sep_cancel)
  have hven_68 := deps.placement.hrm.no_veneers mainAtom.id 0x68
  have hven_78 := deps.placement.hrm.no_veneers mainAtom.id 0x78
  have hven_c8 := deps.placement.hrm.no_veneers mainAtom.id 0xc8
  have hven_dc := deps.placement.hrm.no_veneers mainAtom.id 0xdc
  have hven_e8 := deps.placement.hrm.no_veneers mainAtom.id 0xe8
  let spF := rb0.sp - 1248#64
  obtain ⟨_, hspF_al, hspF_ge, hspF_nz, hspF_bnd⟩ := spF_props m rstk hsp0_al hsp0_bnd
  have hsp96_sub : (rb0.sp - 96#64) - 1152#64 = spF := by dsimp [spF]; bv_omega
  have hstk_split1 : mainStackNeed m rstk = 96 + (1152 + mainStackRem m rstk) := by
    dsimp [mainStackNeed, mainStackRem]; omega
  rw [hstk_split1]
  sym_stack_alloc 96
  sym_steps 7
  sym_stack_alloc 1152
  have hstk_rem_eq : 96 + (1152 + mainStackRem m rstk) - 96 - 1152 = mainStackRem m rstk := by
    omega
  have hsav2 : rb0.sp - 96#64 + 16#64 + 16#64 = (rb0.sp - 96#64) + 32#64 := by bv_omega
  have hsav3 : rb0.sp - 96#64 + 16#64 + 16#64 + 16#64 = (rb0.sp - 96#64) + 48#64 := by bv_omega
  have hsav4 : rb0.sp - 96#64 + 16#64 + 16#64 + 16#64 + 16#64 = (rb0.sp - 96#64) + 64#64 := by
    bv_omega
  have hsav5 :
      rb0.sp - 96#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 = (rb0.sp - 96#64) + 80#64 := by
    bv_omega
  rw [hstk_rem_eq, hsav5, hsav4, hsav3, hsav2, hsp96_sub, split_frame_1152 spF hspF_bnd]
  have hsxtw :
      (BitVec.ofNat 64 (pairs.length + 1) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
        (if (BitVec.ofNat 64 (pairs.length + 1)).getLsbD 31 = true then 0xffffffffffffffff#64
         else 0#64) &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) =
      BitVec.ofNat 64 (pairs.length + 1) := by
    have hb31 : (BitVec.ofNat 64 (pairs.length + 1)).getLsbD 31 = false := by
      rw [BitVec.getLsbD_ofNat]; exact Nat.testBit_lt_two_pow (by omega)
    rw [hb31]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_and, BitVec.or_zero]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : pairs.length + 1 < 2 ^ 64)]
    change (pairs.length + 1) &&& (2 ^ 32 - 1) = pairs.length + 1
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)
  have hsub1 : BitVec.ofNat 64 (pairs.length + 1) - 1#64 = BitVec.ofNat 64 pairs.length := by
    bv_omega
  have hlsr60 : (BitVec.ofNat 64 pairs.length) >>> 60 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
  have hlsl4 : (BitVec.ofNat 64 pairs.length) <<< 4 = BitVec.ofNat 64 (16 * pairs.length) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  rw [hx0, hx1]
  sym_steps 5
  rw [hsp96_sub, hsxtw]
  have hcset :
      BitVec.zeroExtend 64
        (BitVec.truncate 32
          (if (BitVec.ofNat 64 (pairs.length + 1) == 0#64) = true then
            BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
           else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)) = 1#64 := by
    have heq0 : (BitVec.ofNat 64 (pairs.length + 1) == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have htn := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          show (0#64 : BitVec 64).toNat = 0 from rfl] at htn
      omega
    rw [heq0]; rfl
  sym_steps 3
  rw [hcset]
  sym_steps 4
  have hubfm : (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true := rfl
  rw [hubfm]
  simp only [decide_true, Bool.and_self, ↓reduceIte]
  rw [hsub1, hlsr60, hlsl4]
  refine step_main_ccmp_44 hcode ?_
  dsimp only [Carbon.evalCondComparePure, Arm64.ConditionHolds,
    Carbon.evalAddSubNoCarry, Carbon.applyOptPState, MachineRegs.setPState,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr, Arm64.Reg.fromZRBits]
  sym_branch hbr_ls
  · sym_branch hbr_empty
    · have hnil : pairs = [] := by
        have hb := beq_iff_eq.mp hbr_empty
        have htn : (BitVec.ofNat 64 (16 * pairs.length)).toNat = 0 := by rw [hb]; rfl
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      sym_steps 3
      sym_branch hbr_hs
      sym_steps 4
      sym_branch hbr_eq2
      refine reaches_inspect_regs fun rbC hrbC => ?_
      refine reaches_bupd_focus (ptsTo_u64_to_uninit8 spF 0#64) (by sep_frame; exact Entails.rfl)
        (postTarget := ctx ∗ regsOwn rbC ∗ StackBelow spF (mainStackRem m rstk) ∗
          ptsToUninit spF 1152 ∗ readSavedFrame rb0 ∗
          MainCstrBufOwn m.Block 8#64 [] ∗ MainStrVecOwn m.Block 0 8#64 [] ∗
          m.Heap physAvail slotsAvail ∗ rest)
        (by
          rw [split_frame_1152 spF hspF_bnd]
          unfold MainCstrBufOwn MainStrVecOwn readSavedFrame
          simp only [List.isEmpty_nil, ↓reduceIte, and_self,
            Carbon.pure_true, Carbon.emp_sepConj]
          sep_perm) ?_
      simpa using hk 8#64 8#64 0 physAvail slotsAvail rbC
        (Nat.sub_le _ _) (Nat.sub_le _ _)
        (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; rfl) (by rw [hrbC]; rfl)
        (by rw [hrbC]; rfl) (by rw [hrbC]) (by rw [hrbC]; rfl)
        (by rw [hrbC]; exact mainSimdPreserved_refl _)
    · have hn_pos : 1 ≤ pairs.length := by
        rcases Nat.eq_zero_or_pos pairs.length with h0 | hp
        · exfalso; rw [h0] at hbr_empty; simp at hbr_empty
        · exact hp
      have hne_empty : pairs.isEmpty = false := by
        cases hp : pairs with
        | nil => simp [hp] at hn_pos
        | cons _ _ => rfl
      have hphys_step1 : IO_STEP_PHYS ≤ physAvail := by
        have := Nat.mul_le_mul_right IO_STEP_PHYS (show 2 ≤ 2 + remArgvGrowSteps pairs.length 4 by omega)
        omega
      have hslots_step1 : IO_STEP_SLOTS ≤ slotsAvail := by
        have := Nat.mul_le_mul_right IO_STEP_SLOTS (show 2 ≤ 2 + remArgvGrowSteps pairs.length 4 by omega)
        omega
      have hreq1_fc : 16 * pairs.length ≤ FILE_CAP := by dsimp [FILE_CAP]; omega
      have hreq1_max : 16 * pairs.length ≤ MAX_MALLOC_REQ :=
        Nat.le_trans hreq1_fc file_cap_le_max_malloc_req
      have hmp1 := mallocPhysCost_le_io_step hreq1_fc
      have hms1 := mallocSlotsCost_le_io_step (16 * pairs.length)
      sym_steps 2
      sym_call (deps.runtime.rust_no_alloc_shim_ok deps.runtimeCtx)
      have hcs_sh1 : MainSimdPreserved rb0 _ :=
        mainSimdPreserved_step (mainSimdPreserved_refl rb0) hcs
      sym_steps 3
      have halloc1_stk : m.mallocStackNeed ≤ mainStackRem m rstk := by dsimp [mainStackRem]; omega
      have hal1_1 : 1 ≤ (BitVec.ofNat 64 (16 * pairs.length)).toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have hal1_max : (BitVec.ofNat 64 (16 * pairs.length)).toNat ≤ MAX_MALLOC_REQ := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hreq1_max
      have hal1_al :
          (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤
            (BitVec.ofNat 64 (16 * pairs.length)).toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; change 8 ≤ _; omega
      have hal1_p : mallocPhysCost (BitVec.ofNat 64 (16 * pairs.length)).toNat ≤ physAvail := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have hal1_s : mallocSlotsCost (BitVec.ofNat 64 (16 * pairs.length)).toNat ≤ slotsAvail := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      sym_call (deps.runtime.rust_alloc_ok m physAvail slotsAvail deps.runtimeCtx deps.mallocCtx)
      have hcs_pre1 := mainSimdPreserved_step hcs_sh1 hcs
      let cstrBufPtr := (csRetRegs hcs).x0
      sym_open_inv as ⟨hcstr_nz, hcstr_al, _, hcstr_bnd⟩
      have hreq1_tn : (BitVec.ofNat 64 (16 * pairs.length)).toNat = 16 * pairs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hreq1_tn] at hcstr_bnd ⊢
      let pa1 := physAvail - mallocPhysCost (16 * pairs.length)
      let sa1 := slotsAvail - mallocSlotsCost (16 * pairs.length)
      sym_branch hbr_oom1
      · exact absurd (beq_iff_eq.mp hbr_oom1) hcstr_nz
      · sym_steps 4
        sym_branch hbr_lo2
        · exfalso
          simp only [decide_eq_true_eq] at hbr_lo2
          bv_omega
        · sym_steps 4
          refine reaches_inspect_regs fun rbLoop0 hrbLoop0 => ?_
          have hstk64 : 64 ≤ mainStackRem m rstk := by dsimp [mainStackRem]; omega
          let stkRem64 : SepProp :=
            ⌜mainStackRem m rstk ≤ spF.toNat⌝ ∗
              ptsToUninit (spF - BitVec.ofNat 64 (mainStackRem m rstk)) (mainStackRem m rstk - 64)
          have hsb64 : StackBelow spF (mainStackRem m rstk) = (StackBelow spF 64 ∗ stkRem64) :=
            Carbon.stackBelow_split_bottom hstk64
          refine Reaches.mono_pre
            (P' := ctx ∗ regsOwn rbLoop0 ∗ StackBelow spF 64 ∗
              ptsTo cstrBufPtr .full (sliceDescsBytes (pairs.take 0)) ∗
              ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * 0)) (16 * (pairs.length - 0)) ∗
              (stkRem64 ∗
                ptsTo spF .full (leBytes64 0#64) ∗ ptsToUninit (spF + 8#64) 432 ∗
                ptsToUninit (spF + 0x1b8#64) 24 ∗ ptsToUninit (spF + 0x1d0#64) 320 ∗
                ptsToUninit (spF + 0x310#64) 24 ∗ ptsToUninit (spF + 0x328#64) 344 ∗
                readSavedFrame rb0 ∗ m.Block cstrBufPtr (16 * pairs.length) ∗ m.Heap pa1 sa1 ∗ rest))
            (by
              rw [hsb64]
              dsimp only [readSavedFrame]
              simp only [List.take_zero, sliceDescsBytes_nil, Carbon.ptsTo_nil,
                Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]
              sep_perm) ?_
          exact main_strlen_loop deps hspF_al hn_le hargv_bnd hcstr_bnd hctx_argv 0 rbLoop0 hn_pos
            (by rw [hrbLoop0]) (by rw [hrbLoop0]) (by rw [hrbLoop0]) (by rw [hrbLoop0]; simp)
            (by rw [hrbLoop0]; dsimp only; exact hsub1)
            (by rw [hrbLoop0]) (by rw [hrbLoop0])
            (fun rbC0 hspC0 h19C0 h22C0 h24C0 h25C0 h29C0 hsimdC0 => by
              have h0_lt : 0 < pairs.length := hn_pos
              have hslice0 := Entails.trans hctx_argv (cliArgvCstrsOwn_slice_ptsTo h0_lt hargv_bnd)
              let preU0 : SepProp :=
                ⌜pairs[0].1 ≠ 0#64 ∧ 0#8 ∉ pairs[0].2 ∧
                    pairs[0].1.toNat + pairs[0].2.length < 2 ^ 64⌝ ∗
                  (ctx ∗ regsOwn rbC0 ∗ StackBelow spF (mainStackRem m rstk) ∗
                    ptsTo spF .full (leBytes64 0#64) ∗ ptsToUninit (spF + 8#64) 432 ∗
                    ptsToUninit (spF + 0x1b8#64) 24 ∗ ptsToUninit (spF + 0x1d0#64) 320 ∗
                    ptsToUninit (spF + 0x310#64) 24 ∗ ptsToUninit (spF + 0x328#64) 344 ∗
                    readSavedFrame rb0 ∗ ptsTo cstrBufPtr .full (sliceDescsBytes pairs) ∗
                    m.Block cstrBufPtr (16 * pairs.length) ∗ m.Heap pa1 sa1 ∗
                    ptsTo pairs[0].1 .discarded pairs[0].2 ∗ rest)
              refine Reaches.mono_pre (P' := preU0)
                (by
                  dsimp only [preU0]
                  rw [hsb64]
                  conv_lhs => rw [pers_dup ctx, Carbon.sepConj_assoc]
                  exact Entails.trans (sepConj_mono_left _ hslice0) (by sep_perm)) ?_
              refine Reaches.pure_left fun ⟨hp0_nz, _, hp0_bnd⟩ => ?_
              have hx29C0 : rbC0.x29 = rb0.sp - 96#64 := by rw [h29C0, hrbLoop0]
              have hrbC0_eq : rbC0 = { rbC0 with
                  sp := spF, x19 := cstrBufPtr,
                  x22 := cstrBufPtr + BitVec.ofNat 64 (16 * pairs.length),
                  x24 := BitVec.ofNat 64 pairs.length,
                  x25 := BitVec.ofNat 64 pairs.length,
                  x29 := rb0.sp - 96#64 } := by
                cases rbC0; dsimp only at hspC0 h19C0 h22C0 h24C0 h25C0 hx29C0
                subst hspC0 h19C0 h22C0 h24C0 h25C0 hx29C0; rfl
              rw [show regsOwn rbC0 = regsOwn _ from congrArg regsOwn hrbC0_eq]; clear hrbC0_eq
              have hcstr_head := sliceDescsBytes_head_drop1 h0_lt
              have hsret_add : (spF + 0x1b8#64).toNat = (rb0.sp - 1248#64).toNat + 440 := by
                dsimp only [spF]
                rw [BitVec.toNat_add, show (0x1b8#64 : BitVec 64).toNat = 440 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
              have hsret_nz : spF + 0x1b8#64 ≠ 0#64 := fun heq => by
                have hz : (spF + 0x1b8#64).toNat = 0 := by rw [heq]; rfl
                omega
              have hsret_al : (spF + 0x1b8#64).toNat % 8 = 0 := by omega
              have hsret_bnd : (spF + 0x1b8#64).toNat + 24 ≤ 2 ^ 64 := by omega
              let ctxArg0 : SepProp := ctx ∗ ptsTo pairs[0].1 .discarded pairs[0].2
              have hctx0_to : ctxArg0 ⊢ ctx := sepConj_elim_left _ _
              have hcode0 : ctxArg0 ⊢ CodeAtomLoaded mainAtom pl := Entails.trans hctx0_to hcode
              have hsimd_loop0 : MainSimdPreserved rb0 rbLoop0 := by
                rw [hrbLoop0]; exact hcs_pre1
              have hsimd_c0 : MainSimdPreserved rb0 rbC0 :=
                mainSimdPreserved_trans hsimd_loop0 hsimdC0
              rw [hcstr_head]
              sym_steps 2
              sym_call (AbiCallOk.mono_ctx hctx0_to
                (deps.runtime.from_utf8_ok pairs[0].1 (spF + 0x1b8#64) .discarded
                  pairs[0].2 deps.runtimeCtx))
              have hcs_u0 := mainSimdPreserved_step (show MainSimdPreserved rb0 _ from hsimd_c0) hcs
              rw [hutf8 0 h0_lt]
              dsimp only [FromUtf8ResultOwn]
              have hsret_pair0 :
                  (ptsToU64 (spF + 0x1b8#64 + 8#64) .full pairs[0].1 ∗
                    ptsToU64 (spF + 0x1b8#64 + 16#64) .full (BitVec.ofNat 64 pairs[0].2.length)) =
                  ptsTo (spF + 0x1c0#64) .full
                    (leBytes64 pairs[0].1 ++ leBytes64 (BitVec.ofNat 64 pairs[0].2.length)) := by
                have ha1 : (spF + 0x1b8#64) + 8#64 = spF + 0x1c0#64 := by rw [BitVec.add_assoc]; rfl
                have ha2 : (spF + 0x1b8#64) + 16#64 = (spF + 0x1c0#64) + 8#64 := by
                  rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
                rw [ha1, ha2, ← ptsTo_leBytes64_pair]
              rw [Carbon.sepConj_assoc, hsret_pair0]
              unfold ptsToU64 at *
              sym_steps 2
              sym_branch hbr_u0
              sym_steps 1
              have hsret0_uninit :
                  (ptsTo (spF + 0x1b8#64) .full (leBytes64 0#64) ∗
                    ptsTo (spF + 0x1c0#64) .full
                      (leBytes64 pairs[0].1 ++ leBytes64 (BitVec.ofNat 64 pairs[0].2.length))) ⊢
                  |==> ptsToUninit (spF + 0x1b8#64) 24 := by
                have h24 := out24_to_uninit (spF + 0x1b8#64) 0#64 pairs[0].1
                  (BitVec.ofNat 64 pairs[0].2.length)
                dsimp only [ptsToU64] at h24
                rw [← hsret_pair0]
                exact h24
              refine reaches_inspect_regs fun rbPreAl2 hrbPreAl2 => ?_
              let postAl2 : SepProp :=
                ctx ∗ regsOwn rbPreAl2 ∗ StackBelow spF (mainStackRem m rstk) ∗
                  ptsTo spF .full (leBytes64 0#64) ∗ ptsToUninit (spF + 8#64) 432 ∗
                  ptsToUninit (spF + 0x1b8#64) 24 ∗ ptsToUninit (spF + 0x1d0#64) 320 ∗
                  ptsToUninit (spF + 0x310#64) 24 ∗ ptsToUninit (spF + 0x328#64) 344 ∗
                  readSavedFrame rb0 ∗
                  (ptsTo cstrBufPtr .full
                    (leBytes64 pairs[0].1 ++
                      (leBytes64 (BitVec.ofNat 64 pairs[0].2.length) ++
                        sliceDescsBytes (pairs.drop 1)))) ∗
                  m.Block cstrBufPtr (16 * pairs.length) ∗ m.Heap pa1 sa1 ∗ rest
              refine reaches_bupd_focus hsret0_uninit (by sep_frame; exact Entails.rfl)
                (postTarget := postAl2)
                (Entails.trans (Q := postAl2 ∗ ptsTo pairs[0].1 .discarded pairs[0].2)
                  (by dsimp only [postAl2]; sep_perm) (sepConj_elim_left _ _)) ?_
              dsimp only [postAl2]
              rw [← hcstr_head, hrbPreAl2]
              sym_call (deps.runtime.rust_no_alloc_shim_ok deps.runtimeCtx)
              have hcs_sh2 := mainSimdPreserved_step hcs_u0 hcs
              sym_steps 2
              have hmp64 : mallocPhysCost 64 ≤ IO_STEP_PHYS :=
                mallocPhysCost_le_io_step (by dsimp [FILE_CAP]; omega)
              have hms64 : mallocSlotsCost 64 ≤ IO_STEP_SLOTS := mallocSlotsCost_le_io_step 64
              have hal2_p :
                  mallocPhysCost (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64)).toNat ≤ pa1 := by
                have := Nat.mul_le_mul_right IO_STEP_PHYS (show 2 ≤ 2 + remArgvGrowSteps pairs.length 4 by omega)
                change mallocPhysCost 64 ≤ pa1; dsimp [pa1]; omega
              have hal2_s :
                  mallocSlotsCost (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64)).toNat ≤ sa1 := by
                have := Nat.mul_le_mul_right IO_STEP_SLOTS (show 2 ≤ 2 + remArgvGrowSteps pairs.length 4 by omega)
                change mallocSlotsCost 64 ≤ sa1; dsimp [sa1]; omega
              sym_call (deps.runtime.rust_alloc_ok m pa1 sa1 deps.runtimeCtx deps.mallocCtx)
              have hcs_all2 := mainSimdPreserved_step hcs_sh2 hcs
              let strBuf0 := (csRetRegs hcs).x0
              sym_open_inv as ⟨hstr0_nz, hstr0_al, _, hstr0_bnd⟩
              have h64_tn : (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64)).toNat = 64 := rfl
              rw [h64_tn] at hstr0_bnd ⊢
              let pa2 := pa1 - mallocPhysCost 64
              let sa2 := sa1 - mallocSlotsCost 64
              sym_branch hbr_oom2
              · exact absurd (beq_iff_eq.mp hbr_oom2) hstr0_nz
              · have hstr64_split : ptsToUninit strBuf0 64 =
                    (ptsToUninit strBuf0 16 ∗ ptsToUninit (strBuf0 + 16#64) 48) :=
                  Carbon.ptsToUninit_add (m := 16) (n := 48) (by decide)
                have hsp310_split : ptsToUninit (spF + 0x310#64) 24 =
                    (ptsToUninit (spF + 0x310#64) 8 ∗
                      ptsToUninit (spF + 0x318#64) 8 ∗ ptsToUninit (spF + 0x320#64) 8) := by
                  have u1 := Carbon.ptsToUninit_add (addr := spF + 0x310#64) (m := 8) (n := 16) (by decide)
                  have u2 := Carbon.ptsToUninit_add (addr := spF + 0x318#64) (m := 8) (n := 8) (by decide)
                  have a1 : (spF + 0x310#64) + BitVec.ofNat 64 8 = spF + 0x318#64 := by rw [BitVec.add_assoc]; rfl
                  have a2 : (spF + 0x318#64) + BitVec.ofNat 64 8 = spF + 0x320#64 := by rw [BitVec.add_assoc]; rfl
                  rw [u1, a1, u2, a2]
                dsimp only [strBuf0, csRetRegs] at hstr64_split
                rw [hstr64_split, hsp310_split]
                sym_steps 8
                have htake1_eq := sliceDescsBytes_take1 h0_lt
                sym_branch hbr_len1
                · have hlen1 : pairs.length = 1 := by
                    simp only [beq_iff_eq] at hbr_len1
                    have htn := congrArg BitVec.toNat hbr_len1
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                        show (1#64 : BitVec 64).toNat = 1 from rfl] at htn
                    exact htn
                  sym_steps 1
                  sym_branch hbr_1eq2
                  refine reaches_inspect_regs fun rbC1 hrbC1 => ?_
                  have huninit_sp_slots :
                      (ptsTo spF .full (leBytes64 0#64) ∗
                        ptsTo (spF + 0x310#64) .full (leBytes64 4#64) ∗
                        ptsTo (spF + 0x318#64) .full (leBytes64 strBuf0) ∗
                        ptsTo (spF + 0x320#64) .full (leBytes64 1#64)) ⊢
                      |==> (ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x310#64) 24) := by
                    rw [hsp310_split]
                    change _ ⊢ |==> (ptsToUninit _ (leBytes64 0#64).length ∗
                      (ptsToUninit _ (leBytes64 4#64).length ∗
                        (ptsToUninit _ (leBytes64 strBuf0).length ∗
                          ptsToUninit _ (leBytes64 1#64).length)))
                    sep_frame
                  refine reaches_bupd_focus huninit_sp_slots (by sep_frame; exact Entails.rfl)
                    (postTarget := ctx ∗ regsOwn rbC1 ∗ StackBelow spF (mainStackRem m rstk) ∗
                      ptsToUninit spF 1152 ∗ readSavedFrame rb0 ∗
                      MainCstrBufOwn m.Block cstrBufPtr pairs ∗
                      MainStrVecOwn m.Block 4 strBuf0 pairs ∗ m.Heap pa2 sa2 ∗ rest)
                    (by
                      rw [split_frame_1152 spF hspF_bnd, htake1_eq]
                      have htk_all1 : pairs.take 1 = pairs := by rw [← hlen1, List.take_length]
                      rw [htk_all1]
                      have hp_cstr : cstrBufPtr ≠ 0#64 ∧ cstrBufPtr.toNat % 16 = 0 ∧
                          cstrBufPtr.toNat + 16 * pairs.length ≤ 2 ^ 64 :=
                        ⟨hcstr_nz, hcstr_al, hcstr_bnd⟩
                      have hp_str : 4 ≤ 4 ∧ 1 ≤ 4 ∧ 4 ≤ 4096 ∧
                          strBuf0 ≠ 0#64 ∧ strBuf0.toNat % 16 = 0 ∧
                          strBuf0.toNat + 16 * 4 ≤ 2 ^ 64 :=
                        ⟨by decide, by decide, by decide, hstr0_nz, hstr0_al, hstr0_bnd⟩
                      unfold MainCstrBufOwn MainStrVecOwn
                      dsimp only [strBuf0, csRetRegs, pa2, sa2] at hp_str ⊢
                      simp only [hne_empty, Bool.false_eq_true, ↓reduceIte]
                      rw [hlen1] at hp_cstr ⊢
                      rw [eq_true hp_cstr, eq_true hp_str]
                      simp only [Carbon.pure_true, Carbon.emp_sepConj]
                      sep_perm) ?_
                  have hne2 : pairs.length ≠ 2 := by omega
                  simp only [hne2, ↓reduceIte] at hk
                  exact hk cstrBufPtr strBuf0 4 pa2 sa2 rbC1
                    (by
                      have := Nat.mul_le_mul_right IO_STEP_PHYS (show 2 ≤ 2 + remArgvGrowSteps pairs.length 4 by omega)
                      dsimp [pa2, pa1]; omega)
                    (by
                      have := Nat.mul_le_mul_right IO_STEP_SLOTS (show 2 ≤ 2 + remArgvGrowSteps pairs.length 4 by omega)
                      dsimp [sa2, sa1]; omega)
                    (by rw [hrbC1])
                    (by rw [hrbC1])
                    (by rw [hrbC1]) (by rw [hrbC1]; rfl) (by rw [hrbC1]; simp [hlen1])
                    (by rw [hrbC1]; rfl) (by rw [hrbC1]) (by rw [hrbC1]; exact hcs_all2)
                · have hn_ge2 : 2 ≤ pairs.length := by
                    have hne1 : pairs.length ≠ 1 := fun heq => by
                      rw [heq, beq_self_eq_true] at hbr_len1; cases hbr_len1
                    omega
                  sym_steps 3
                  refine reaches_inspect_regs fun rbPush0 hrbPush0 => ?_
                  have hstk_dr : 112 + Nat.max 64 m.reallocStackNeed ≤ mainStackRem m rstk := by
                    simp only [mainStackRem, Nat.max_def]; split <;> omega
                  let stkRemDr : SepProp :=
                    ⌜mainStackRem m rstk ≤ spF.toNat⌝ ∗
                      ptsToUninit (spF - BitVec.ofNat 64 (mainStackRem m rstk))
                        (mainStackRem m rstk - (112 + Nat.max 64 m.reallocStackNeed))
                  have hsb_dr : StackBelow spF (mainStackRem m rstk) =
                      (StackBelow spF (112 + Nat.max 64 m.reallocStackNeed) ∗ stkRemDr) :=
                    Carbon.stackBelow_split_bottom hstk_dr
                  have hpa2_rem : remArgvGrowSteps pairs.length 4 * IO_STEP_PHYS ≤ pa2 := by
                    have := Nat.add_mul 2 (remArgvGrowSteps pairs.length 4) IO_STEP_PHYS
                    dsimp [pa2, pa1]; omega
                  have hsa2_rem : remArgvGrowSteps pairs.length 4 * IO_STEP_SLOTS ≤ sa2 := by
                    have := Nat.add_mul 2 (remArgvGrowSteps pairs.length 4) IO_STEP_SLOTS
                    dsimp [sa2, sa1]; omega
                  refine Reaches.mono_pre
                    (P' := ctx ∗ regsOwn rbPush0 ∗
                      StackBelow spF (112 + Nat.max 64 m.reallocStackNeed) ∗
                      ptsToUninit (spF + 0x1b8#64) 24 ∗
                      ptsToU64 (spF + 0x310#64) .full (BitVec.ofNat 64 4) ∗
                      ptsToU64 (spF + 0x318#64) .full strBuf0 ∗
                      ptsToU64 (spF + 0x320#64) .full (BitVec.ofNat 64 1) ∗
                      ptsTo cstrBufPtr .full (sliceDescsBytes pairs) ∗
                      ptsTo strBuf0 .full (sliceDescsBytes (pairs.take 1)) ∗
                      ptsToUninit (strBuf0 + BitVec.ofNat 64 (16 * 1)) (16 * (4 - 1)) ∗
                      m.Block strBuf0 (16 * 4) ∗ m.Heap pa2 sa2 ∗
                      (stkRemDr ∗
                        ptsTo spF .full (leBytes64 0#64) ∗ ptsToUninit (spF + 8#64) 432 ∗
                        ptsToUninit (spF + 0x1d0#64) 320 ∗ ptsToUninit (spF + 0x328#64) 344 ∗
                        readSavedFrame rb0 ∗ m.Block cstrBufPtr (16 * pairs.length) ∗ rest))
                    (by rw [hsb_dr, htake1_eq]; unfold ptsToU64; dsimp only [strBuf0, csRetRegs, pa2, sa2]; sep_perm) ?_
                  exact main_push_loop deps hspF_al hspF_nz hspF_bnd hn_le hargv_bnd
                    hcstr_bnd hutf8 hctx_argv pairs.length 1 4 pa2 sa2 strBuf0 rbPush0
                    (by omega) (Nat.le_refl 1) hn_ge2 (Nat.le_refl 4) (by decide) (by decide)
                    hstr0_nz hstr0_al hstr0_bnd hpa2_rem hsa2_rem
                    (by rw [hrbPush0]) (by rw [hrbPush0]; rfl) (by rw [hrbPush0]; rfl) (by rw [hrbPush0]; rfl)
                    (by rw [hrbPush0]; rfl) (by rw [hrbPush0]) (by rw [hrbPush0]) (by rw [hrbPush0]; rfl)
                    (fun fCap pa3 sa3 fPtr rbDone hf4 hfle hf4096 hfnz hfal hfbnd hpa3 hsa3
                        hdsp hd19 hd21 hd24 hd29 hdsimd => by
                      dsimp only [spF] at *
                      have hrbD_eq : rbDone = { rbDone with
                          sp := rb0.sp - 1248#64, x19 := cstrBufPtr,
                          x21 := BitVec.ofNat 64 pairs.length,
                          x24 := BitVec.ofNat 64 pairs.length } := by
                        cases rbDone; dsimp only at hdsp hd19 hd21 hd24
                        subst hdsp hd19 hd21 hd24; rfl
                      rw [show regsOwn rbDone = regsOwn _ from congrArg regsOwn hrbD_eq]; clear hrbD_eq
                      unfold ptsToU64
                      sym_steps 2
                      sym_branch hbr_cmn1
                      · exfalso
                        have hb := beq_iff_eq.mp hbr_cmn1
                        have htn : (BitVec.ofNat 64 fCap + 1#64).toNat = 0 := by rw [hb]; rfl
                        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                            show (1#64 : BitVec 64).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn
                        omega
                      · sym_steps 2
                        have huninit_sp_done :
                            (ptsTo spF .full (leBytes64 0#64) ∗
                              ptsTo (spF + 0x310#64) .full (leBytes64 (BitVec.ofNat 64 fCap)) ∗
                              ptsTo (spF + 0x318#64) .full (leBytes64 fPtr) ∗
                              ptsTo (spF + 0x320#64) .full (leBytes64 (BitVec.ofNat 64 pairs.length))) ⊢
                            |==> (ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x310#64) 24) := by
                          rw [hsp310_split]
                          change _ ⊢ |==> (ptsToUninit _ (leBytes64 0#64).length ∗
                            (ptsToUninit _ (leBytes64 (BitVec.ofNat 64 fCap)).length ∗
                              (ptsToUninit _ (leBytes64 fPtr).length ∗
                                ptsToUninit _ (leBytes64 (BitVec.ofNat 64 pairs.length)).length)))
                          sep_frame
                        have hpa3_tot : physAvail - (2 + remArgvGrowSteps pairs.length 4) * IO_STEP_PHYS ≤ pa3 := by
                          have := Nat.add_mul 2 (remArgvGrowSteps pairs.length 4) IO_STEP_PHYS
                          dsimp [pa2, pa1] at hpa3; omega
                        have hsa3_tot : slotsAvail - (2 + remArgvGrowSteps pairs.length 4) * IO_STEP_SLOTS ≤ sa3 := by
                          have := Nat.add_mul 2 (remArgvGrowSteps pairs.length 4) IO_STEP_SLOTS
                          dsimp [sa2, sa1] at hsa3; omega
                        have hx29_done : rbDone.x29 = rb0.sp - 96#64 := by
                          rw [hd29, hrbPush0]
                        have hsimd_push0 : MainSimdPreserved rb0 rbPush0 := by
                          rw [hrbPush0]; exact hcs_all2
                        have hsimd_done := mainSimdPreserved_trans hsimd_push0 hdsimd
                        have hpack_done : ∀ (rbOut : MachineRegs),
                            (ctx ∗ regsOwn rbOut ∗
                              (ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x310#64) 24) ∗
                              ptsToUninit (spF + 8#64) 432 ∗ ptsToUninit (spF + 0x1b8#64) 24 ∗
                              ptsToUninit (spF + 0x1d0#64) 320 ∗ ptsToUninit (spF + 0x328#64) 344 ∗
                              stkRemDr ∗
                              StackBelow spF (112 + Nat.max 64 m.reallocStackNeed) ∗
                              readSavedFrame rb0 ∗
                              ptsTo cstrBufPtr .full (sliceDescsBytes pairs) ∗
                              m.Block cstrBufPtr (16 * pairs.length) ∗
                              ptsTo fPtr .full (sliceDescsBytes pairs) ∗
                              ptsToUninit (fPtr + BitVec.ofNat 64 (16 * pairs.length))
                                (16 * (fCap - pairs.length)) ∗
                              m.Block fPtr (16 * fCap) ∗ m.Heap pa3 sa3 ∗ rest) ⊢
                            (ctx ∗ regsOwn rbOut ∗ StackBelow spF (mainStackRem m rstk) ∗
                              ptsToUninit spF 1152 ∗ readSavedFrame rb0 ∗
                              MainCstrBufOwn m.Block cstrBufPtr pairs ∗
                              MainStrVecOwn m.Block fCap fPtr pairs ∗ m.Heap pa3 sa3 ∗ rest) := by
                          intro rbOut
                          rw [hsb_dr, split_frame_1152 spF hspF_bnd]
                          have hp_cstr : cstrBufPtr ≠ 0#64 ∧ cstrBufPtr.toNat % 16 = 0 ∧
                              cstrBufPtr.toNat + 16 * pairs.length ≤ 2 ^ 64 :=
                            ⟨hcstr_nz, hcstr_al, hcstr_bnd⟩
                          have hp_str : 4 ≤ fCap ∧ pairs.length ≤ fCap ∧ fCap ≤ 4096 ∧
                              fPtr ≠ 0#64 ∧ fPtr.toNat % 16 = 0 ∧
                              fPtr.toNat + 16 * fCap ≤ 2 ^ 64 :=
                            ⟨hf4, hfle, hf4096, hfnz, hfal, hfbnd⟩
                          unfold MainCstrBufOwn MainStrVecOwn
                          simp only [hne_empty, Bool.false_eq_true, ↓reduceIte]
                          rw [eq_true hp_cstr, eq_true hp_str]
                          simp only [Carbon.pure_true, Carbon.emp_sepConj]
                          dsimp only [spF]
                          sep_perm
                        sym_branch hbr_ne2
                        · have hne2 : pairs.length ≠ 2 := fun heq => by
                            rw [heq, bne_self_eq_false] at hbr_ne2; cases hbr_ne2
                          refine reaches_inspect_regs fun rbOut3 hrbOut3 => ?_
                          refine reaches_bupd_focus huninit_sp_done (by sep_frame; exact Entails.rfl)
                            (postTarget := _)
                            (Entails.trans (by sep_perm) (hpack_done rbOut3)) ?_
                          have hgoal := hk cstrBufPtr fPtr fCap pa3 sa3 rbOut3 hpa3_tot hsa3_tot
                            (by rw [hrbOut3]) (by rw [hrbOut3]; exact hx29_done)
                            (by rw [hrbOut3]) (by rw [hrbOut3]) (by rw [hrbOut3])
                            (by rw [hrbOut3]) (by rw [hrbOut3]) (by rw [hrbOut3]; exact hsimd_done)
                          simpa only [hne2, ↓reduceIte] using hgoal
                        · have heq2 : pairs.length = 2 := by
                            have hb_eq := bne_eq_false_iff_eq.mp hbr_ne2
                            have htn := congrArg BitVec.toNat hb_eq
                            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                                show (2#64 : BitVec 64).toNat = 2 from rfl] at htn
                            exact htn
                          refine reaches_inspect_regs fun rbOut2 hrbOut2 => ?_
                          refine reaches_bupd_focus huninit_sp_done (by sep_frame; exact Entails.rfl)
                            (postTarget := _)
                            (Entails.trans (by sep_perm) (hpack_done rbOut2)) ?_
                          have hgoal := hk cstrBufPtr fPtr fCap pa3 sa3 rbOut2 hpa3_tot hsa3_tot
                            (by rw [hrbOut2]) (by rw [hrbOut2]; exact hx29_done)
                            (by rw [hrbOut2]) (by rw [hrbOut2]) (by rw [hrbOut2])
                            (by rw [hrbOut2]) (by rw [hrbOut2]) (by rw [hrbOut2]; exact hsimd_done)
                          simpa only [heq2, ↓reduceIte] using hgoal))
  · exfalso
    have hle_max : BitVec.ofNat 64 (16 * pairs.length) ≤ 0x7ffffffffffffff8#64 := by bv_omega
    exact absurd hle_max (by simpa using hbr_ls)

end LibsignalBinary.Proofs.Cli.MainExecParse4
