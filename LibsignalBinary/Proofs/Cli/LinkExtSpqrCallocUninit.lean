/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a

/-!
# Uninitialized Full-Range `calloc` & `___rust_alloc_zeroed` (`Cli.LinkExtSpqrCallocUninit`)

Proves stripped-safe full-range (`1 ≤ nmemb * sz ≤ MAX_MALLOC_REQ`) uninitialized allocation
contracts (`0` `MuslRustLeavesPlacement` / `MuslRustLeavesCtx` assumptions) for
[LibsignalBinary](../../../README.md):
1. `callocUninitSpec` & `calloc_uninit_sym_ok_at`: full-range (`1 ≤ nmemb * sz ≤ MAX_MALLOC_REQ`)
   `calloc` contract returning `ptsToUninit ptr total` across both `__malloc_allzerop = 0#64`
   (`step_calloc_clear_38` + `ptsTo_uninit_of_full`) and `__malloc_allzerop = 1#64` (direct epilogue).
2. `cli_rust_alloc_zeroed_uninit_core_ok` & `cli_rust_alloc_zeroed_uninit_ok`: public export
   discharging `AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx (rdlAllocSpec m.Heap m.Block pa sa cliCallocStack)`
   for `Cli/Top.lean`, `Cli.LinkExtSpqr`, and `Cli.LinkExtProtocol`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtSpqrCallocUninit

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails ptsTo ptsToU32 ptsToUninit
  CodeAtomLoaded RODataAtomLoaded AbiSpec AbiCallOk Reaches MachineRegs CalleeSavedPreserved
  StackBelow regsOwn GName VaGranularity
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r bupd_sepConj bupd_sepExists
  ptsTo_uninit_of_full stackBelow_free_uninit
  sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left
  step_atom_call26_frameX30)
open AtomSep.ObjLink (LinkPlacement relocSiteAt)
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess)
open VerifiedLibraries.MuslRust (ErrnoOwn memsetAtom memsetUninitSpec memset_uninit_sym_ok)
open VerifiedLibraries.Mallocng (MallocngPlacement MallocngExtPlacement MallocngExtCodeCtx
  MallocngDepsIfaceAt MallocngCodeRodataCtx HeapStatePred Gib2IfacePred MallocngHeapPAt
  MallocngBlock callocAtom malloc_allzeropAtom malloc_replacedAtom malloc_size_classesAtom
  CallocFrame callocStackFastSep callocClearPost sp_sub48_aligned16 stack48_split_calloc
  reaches_bind_regs_calloc step_calloc_clear_38 mallocNonOomSpec mallocNonOomSpec_frameX30
  mallocAllzeropSpec mallocAllzeropSpec_frameX30 malloc_allzerop_p_sym_ok_at
  mmapOpenHeapSepAt allocMetaStateSepAt
  mmapOpenHeapSepAt_to_heapPAt sepList)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustAllocZeroedSym rdlAllocSpec
  callocCustomSpec rust_alloc_zeroed_of_callocCustom_shim_ok
  rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom)
open LibsignalBinary.Generated.Runtime (rNvCs1njKG4L9aB3_7_rustc19_rust_alloc_zeroedAtom)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement LibsignalCliStaticLoaded
  LibsignalCliCoreLoaded CliAllLoadedCtx
  libsignalCliStaticLoaded_to_core libsignalCliStaticLoaded_to_cliAll)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (
  abiCallOk_frame_conseq mallocngWithFrame
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliShaHwStorageInv cliMkMallocngGib2RawOnExit cliMkMallocngGib2OnExit
  cliMkMallocngGib2Raw cliMkMallocngGib2
)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (cliMuslAllocDepsGib2)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliCallocStack)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded CliNonProtocolNoMlKemLoaded LibsignalCliCoreNoMlKemNoMainLoaded
  cliStartupPlacement_of_full libsignalCliCoreLoaded_to_noMlKemNoMain
  noMlKem_to_cliAll noMlKem_to_core nonProtocol_to_cliAll nonProtocol_to_core
  nonProtocol_to_noMlKem
)

/-! ## 1. Full-Range (`MAX_MALLOC_REQ`) Uninitialized `calloc` Contract -/

/-- Uninitialized full-range (`1 ≤ nmemb * sz ≤ MAX_MALLOC_REQ`) `calloc(nmemb, sz)` contract. -/
@[expose] def callocUninitSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec :=
  callocCustomSpec stackNeed
    (fun nmemb sz =>
      let total := nmemb * sz
      ⌜1 ≤ total ∧ total ≤ MAX_MALLOC_REQ ∧
        mallocPhysCost total ≤ physAvail ∧ mallocSlotsCost total ≤ slotsAvail⌝ ∗
      heap physAvail slotsAvail)
    (fun nmemb sz ptr =>
      let total := nmemb * sz
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + total ≤ USER_VA_LIMIT ∧ ptr.toNat + total ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr total ∗
      block ptr total ∗
      heap (physAvail - mallocPhysCost total) (slotsAvail - mallocSlotsCost total))

private theorem umulh_eq_zero_of_lt {a b : BitVec 64} (hlt : a.toNat * b.toNat < 2 ^ 64) :
    (((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  have ha : (a.zeroExtend 128).toNat = a.toNat := by have := a.isLt; simp; omega
  have hb : (b.zeroExtend 128).toNat = b.toNat := by have := b.isLt; simp; omega
  have hprod : (a.zeroExtend 128 * b.zeroExtend 128).toNat = a.toNat * b.toNat := by
    rw [BitVec.toNat_mul, ha, hb, Nat.mod_eq_of_lt (by omega : a.toNat * b.toNat < 2 ^ 128)]
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hprod]; omega

private theorem mul_comm_ofNat_of_lt {a b : BitVec 64} (hlt : a.toNat * b.toNat < 2 ^ 64) :
    b * a = BitVec.ofNat 64 (a.toNat * b.toNat) := by
  rw [BitVec.mul_comm]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem step_calloc_prologue {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {rb0 : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (h1 : 1 ≤ rb0.x0.toNat * rb0.x1.toNat)
    (hlt64 : rb0.x0.toNat * rb0.x1.toNat < 2 ^ 64)
    (hcont : ∀ rb_20 : MachineRegs,
      48 ≤ rb0.sp.toNat →
      CallocFrame rb0 rb_20 →
      rb_20.x21 = rb0.x21 →
      rb_20.x0 = BitVec.ofNat 64 (rb0.x0.toNat * rb0.x1.toNat) →
      rb_20.x19 = BitVec.ofNat 64 (rb0.x0.toNat * rb0.x1.toNat) →
      Reaches onExit (pl.atomAddr callocAtom.id + 0x20#64)
        (ctx ∗ regsOwn rb_20 ∗ callocStackFastSep rb0 (rb0.sp - 0x30#64) 4880 ∗ F) post) :
    Reaches onExit (pl.atomAddr callocAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4928 ∗ F) post := by
  refine Reaches.assert_pure (φ := 4928 ≤ rb0.sp.toNat) (by unfold StackBelow; sep_frame)
    fun hsp_bound => ?_
  have hsp48 : 48 ≤ rb0.sp.toNat := by omega
  have _hsp'_al : (rb0.sp - 0x30#64).toNat % 16 = 0 := sp_sub48_aligned16 hsp0 hsp48
  have hx1_nz : rb0.x1 ≠ 0#64 := fun hx1z => by rw [hx1z] at h1; simp at h1
  rw [show pl.atomAddr callocAtom.id = pl.atomAddr callocAtom.id + BitVec.ofNat 64 0 by simp]
  sym_stack_alloc 0x30
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb0 ∗ ptsToUninit (rb0.sp - 0x30#64) 48 ∗
      StackBelow (rb0.sp - 0x30#64) 4880 ∗ F) (by sep_frame) ?_
  rw [stack48_split_calloc (rb0.sp - 0x30#64)]
  sym_steps 3
  sym_branch hcbz_x1
  · exfalso; exact hx1_nz (by simpa using hcbz_x1)
  sym_steps 1
  sym_branch hcbnz_x2
  · exfalso; rw [umulh_eq_zero_of_lt hlt64] at hcbnz_x2; simp at hcbnz_x2
  sym_steps 2
  refine reaches_bind_regs_calloc fun rb_20 hrb_20 => ?_
  have hf_20 : CallocFrame rb0 rb_20 := by
    rw [hrb_20]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hx0_20 : rb_20.x0 = BitVec.ofNat 64 (rb0.x0.toNat * rb0.x1.toNat) := by
    rw [hrb_20]; exact mul_comm_ofNat_of_lt hlt64
  have hx19_20 : rb_20.x19 = BitVec.ofNat 64 (rb0.x0.toNat * rb0.x1.toNat) := by
    rw [hrb_20]; exact mul_comm_ofNat_of_lt hlt64
  refine Reaches.mono_pre ?_ (hcont rb_20 hsp48 hf_20 (by rw [hrb_20]) hx0_20 hx19_20)
  unfold callocStackFastSep; sep_frame

private theorem calloc_stack48_reclaim (rb0 : MachineRegs) (hsp48 : 48 ≤ rb0.sp.toNat) :
    let sp' := rb0.sp - 0x30#64
    (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
      ptsToUninit (sp' + 0x20#64) 16 ∗
      StackBelow sp' 4880) ⊢ |==> StackBelow rb0.sp 4928 := by
  intro sp'
  have hu0 : ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ⊢ |==> ptsToUninit sp' 16 := by
    simpa [List.length_append, AtomSep.Pure.leBytes64_length] using
      ptsTo_uninit_of_full sp' (leBytes64 rb0.x29 ++ leBytes64 rb0.x30)
  have hu1 : ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ⊢
      |==> ptsToUninit (sp' + 0x10#64) 16 := by
    simpa [List.length_append, AtomSep.Pure.leBytes64_length] using
      ptsTo_uninit_of_full (sp' + 0x10#64) (leBytes64 rb0.x19 ++ leBytes64 rb0.x20)
  have h48_eq :
      (ptsToUninit sp' 16 ∗ ptsToUninit (sp' + 0x10#64) 16 ∗
        ptsToUninit (sp' + 0x20#64) 16 ∗ StackBelow sp' 4880) =
      StackBelow rb0.sp 4928 := by
    have h1 :
        (ptsToUninit sp' 16 ∗ ptsToUninit (sp' + 0x10#64) 16 ∗
          ptsToUninit (sp' + 0x20#64) 16 ∗ StackBelow sp' 4880) =
        (StackBelow sp' 4880 ∗
          (ptsToUninit sp' 16 ∗ ptsToUninit (sp' + 0x10#64) 16 ∗ ptsToUninit (sp' + 0x20#64) 16)) := by
      sep_perm
    rw [h1, ← stack48_split_calloc sp']
    dsimp only [sp']
    change (StackBelow (rb0.sp - BitVec.ofNat 64 48) (4928 - 48) ∗
      ptsToUninit (rb0.sp - BitVec.ofNat 64 48) 48) = StackBelow rb0.sp 4928
    rw [stackBelow_free_uninit hsp48, Nat.sub_add_cancel (by decide : 48 ≤ 4928)]
  rw [← h48_eq]
  have hboth := Entails.trans (sepConj_mono hu0 hu1) (bupd_sepConj _ _)
  have htrip := Entails.trans (sepConj_mono hboth Entails.rfl)
    (bupd_frame_r _ (ptsToUninit (sp' + 0x20#64) 16 ∗ StackBelow sp' 4880))
  simpa [sepConj_assoc] using htrip

/-- Granularity-generic (`vg : VaGranularity`) full-range (`1 ≤ nmemb * sz ≤ MAX_MALLOC_REQ`)
uninitialized `calloc` contract with strong `malloc_allzeropAtom`. -/
theorem calloc_uninit_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (physAvail slotsAvail : Nat)
    (hm_ok : AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocNonOomSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) physAvail slotsAvail 4880)) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocUninitSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) physAvail slotsAvail 4928) := by
  rw [hplExt.sym_calloc]
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [callocUninitSpec, callocCustomSpec]
  let total := rb0.x0.toNat * rb0.x1.toNat
  refine Reaches.assert_pure
    (φ := 1 ≤ total ∧ total ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost total ≤ physAvail ∧ mallocSlotsCost total ≤ slotsAvail)
    (by sep_frame) fun ⟨h1, hmax, hpcost, hscost⟩ => ?_
  have hlt64 : total < 2 ^ 64 := Nat.lt_of_le_of_lt hmax (by decide)
  refine Reaches.mono_pre
    (show (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4928 ∗
        (⌜1 ≤ total ∧ total ≤ MAX_MALLOC_REQ ∧
          mallocPhysCost total ≤ physAvail ∧ mallocSlotsCost total ≤ slotsAvail⌝ ∗
          MallocngHeapPAt vg P γ pl physAvail slotsAvail)) ⊢
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4928 ∗
        MallocngHeapPAt vg P γ pl physAvail slotsAvail) by sep_frame) ?_
  refine step_calloc_prologue hcode_calloc hsp0 h1 hlt64
    fun rb_20 hsp48 hf_20 hx21_20 hx0_20 hx19_20 => ?_
  let sp' := rb0.sp - 0x30#64
  have hsp'_al : sp'.toNat % 16 = 0 := sp_sub48_aligned16 hsp0 hsp48
  have hsp_20_al : rb_20.sp.toNat % 16 = 0 := by rw [hf_20.sp_eq]; exact hsp'_al
  have hx0_20_nat : rb_20.x0.toNat = total := by
    rw [hx0_20, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  let mSpec := mallocNonOomSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) physAvail slotsAvail 4880
  have hrel20 : relocSiteAt callocAtom.relocs 0x20 =
      some { offset := 0x20, kind := .call26, target := .sym "malloc" false, addend := 0 } := by
    decide +kernel
  have htgt20 : pl.callTarget callocAtom.id 0x20 (.sym "malloc" false) = pl.symAddr "malloc" := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hplExt.ven_calloc_malloc]; rfl
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb_20 ∗ StackBelow rb_20.sp 4880 ∗ mSpec.pre rb_20 ∗
      (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsToUninit (sp' + 0x20#64) 16))
    (by
      dsimp only [mSpec, mallocNonOomSpec]; unfold callocStackFastSep
      rw [hf_20.sp_eq, hx0_20_nat]
      have hp_m : 1 ≤ total ∧ total ≤ MAX_MALLOC_REQ ∧
          mallocPhysCost total ≤ physAvail ∧ mallocSlotsCost total ≤ slotsAvail :=
        ⟨h1, hmax, hpcost, hscost⟩
      sep_frame) ?_
  refine step_atom_call26_frameX30
    (mallocNonOomSpec_frameX30 (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) physAvail slotsAvail 4880)
    hcode_calloc hrel20 (by decide) (by decide) rfl (by decide +kernel) (by decide)
    hsp_20_al (Nat.le_refl 4880) (by rw [htgt20]; exact hm_ok) fun rb_m hcs_m => ?_
  rw [BitVec.add_assoc, show BitVec.ofNat 64 0x20 + 4#64 = 0x24#64 from rfl]
  have hf_m : CallocFrame rb0 rb_m := CallocFrame.of_call hf_20 hcs_m
  have hx21_m : rb_m.x21 = rb0.x21 := hcs_m.x21_eq.trans hx21_20
  have hx19_m : rb_m.x19 = BitVec.ofNat 64 total := hcs_m.x19_eq.trans hx19_20
  dsimp only [mSpec, mallocNonOomSpec]
  rw [hf_20.sp_eq, hx0_20_nat]
  let ptr := rb_m.x0
  let pa' := physAvail - mallocPhysCost total
  let sa' := slotsAvail - mallocSlotsCost total
  refine Reaches.assert_pure
    (φ := ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + total ≤ USER_VA_LIMIT ∧ ptr.toNat + total ≤ 2 ^ 64)
    (by dsimp only [ptr]; sep_frame) fun ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ => ?_
  conv => arg 3; unfold MallocngHeapPAt; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun stQ => Reaches.exists_left fun peQ =>
    Reaches.exists_left fun seQ => Reaches.exists_left fun retiredIdsQ => ?_
  refine Reaches.assert_pure
    (φ := VerifiedLibraries.Mallocng.Pure.MallocngStateInv stQ ∧
      4096 * stQ.metaAreas.length +
        (stQ.groups.map VerifiedLibraries.Mallocng.Pure.GroupDesc.physBytes).sum +
        pa' + peQ ≤ VerifiedLibraries.Mallocng.maxHeapPhysInit vg ∧
      P stQ pa' peQ sa' seQ)
    (by dsimp only [pa', sa']; sep_frame) fun ⟨hinvQ, hcapQ, hPQ⟩ => ?_
  have hrep_al : (pl.symAddr "__malloc_replaced").toNat % 4 = 0 := by
    rw [hpl.sym_malloc_replaced]; exact hpl.replaced_align
  have hrep_bnd : (pl.symAddr "__malloc_replaced").toNat + 4 ≤ 2 ^ 64 := by
    have := hpl.replaced_bound; unfold USER_VA_LIMIT at this; rw [hpl.sym_malloc_replaced]; omega
  let R_mid : SepProp :=
    MallocngBlock γ ptr total ∗
    AtomSep.ghostNatMapAuth γ stQ.allocTable ∗
    sepList (fun aid => AtomSep.ghostNatMapFrag γ aid .full []) retiredIdsQ ∗
    VerifiedLibraries.Mallocng.mallocCtxSep (pl.atomAddr VerifiedLibraries.Mallocng.malloc_contextAtom.id) stQ ∗
    ptsToU32 (pl.atomAddr VerifiedLibraries.Mallocng.malloc_lockAtom.id) .full 0#32 ∗
    AtomSep.brkOwn stQ.brkStart stQ.brkCur ∗ ErrnoOwn ∗
    AtomSep.protNoneRange stQ.availMetaAreaBrk (4096 * stQ.availMetaAreas) ∗
    sepList (VerifiedLibraries.Mallocng.metaAreaSep stQ.secret) stQ.metaAreas ∗
    sepList (VerifiedLibraries.Mallocng.freeMetaNodeSep stQ.freeMetaRing) stQ.freeMetaRing.zipIdx ∗
    sepList (VerifiedLibraries.Mallocng.groupSepAt vg) stQ.groups ∗
    AtomSep.physMem (pa' + peQ) ∗ AtomSep.vaSlotsAt vg (sa' + seQ)
  have hpre_24 :
      (ctx ∗ regsOwn rb_m ∗ StackBelow sp' 4880 ∗
        (⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + total ≤ USER_VA_LIMIT ∧ ptr.toNat + total ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr total ∗ MallocngBlock γ ptr total ∗
          (⌜VerifiedLibraries.Mallocng.Pure.MallocngStateInv stQ ∧
            4096 * stQ.metaAreas.length +
              (stQ.groups.map VerifiedLibraries.Mallocng.Pure.GroupDesc.physBytes).sum +
              pa' + peQ ≤ VerifiedLibraries.Mallocng.maxHeapPhysInit vg ∧ P stQ pa' peQ sa' seQ⌝ ∗
            AtomSep.ghostNatMapAuth γ stQ.allocTable ∗
            sepList (fun aid => AtomSep.ghostNatMapFrag γ aid .full []) retiredIdsQ ∗
            VerifiedLibraries.Mallocng.mallocCtxSep (pl.atomAddr VerifiedLibraries.Mallocng.malloc_contextAtom.id) stQ ∗
            ptsToU32 (pl.atomAddr VerifiedLibraries.Mallocng.malloc_lockAtom.id) .full 0#32 ∗
            ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
            AtomSep.brkOwn stQ.brkStart stQ.brkCur ∗ ErrnoOwn ∗
            AtomSep.protNoneRange stQ.availMetaAreaBrk (4096 * stQ.availMetaAreas) ∗
            sepList (VerifiedLibraries.Mallocng.metaAreaSep stQ.secret) stQ.metaAreas ∗
            sepList (VerifiedLibraries.Mallocng.freeMetaNodeSep stQ.freeMetaRing) stQ.freeMetaRing.zipIdx ∗
            sepList (VerifiedLibraries.Mallocng.groupSepAt vg) stQ.groups ∗
            AtomSep.physMem (pa' + peQ) ∗ AtomSep.vaSlotsAt vg (sa' + seQ))) ∗
        (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsToUninit (sp' + 0x20#64) 16)) ⊢
      (ctx ∗ regsOwn rb_m ∗
        ptsToU32 (pl.symAddr "__malloc_replaced") .full 0#32 ∗
        (callocStackFastSep rb0 sp' 4880 ∗ ptsToUninit ptr total ∗ R_mid)) := by
    rw [hpl.sym_malloc_replaced]; unfold callocStackFastSep; dsimp only [R_mid]; sep_frame
  refine Reaches.mono_pre hpre_24 ?_
  have hrb_m : rb_m = { rb_m with
      sp := sp', x0 := ptr, x19 := BitVec.ofNat 64 total, x21 := rb0.x21 } := by
    rw [AtomSep.MachineRegs.eta_eq rb_m, hf_m.sp_eq, hx19_m, hx21_m]
  rw [hrb_m]
  sym_steps 1
  sym_branch hcbz_ptr
  · exfalso; exact hptr_nz (by simpa using hcbz_ptr)
  sym_steps 2
  sym_branch _hcbz_rep
  refine reaches_bind_regs_calloc fun rb_ac hrb_ac => ?_
  have hf_ac : CallocFrame rb0 rb_ac :=
    CallocFrame.of_simd_eq hf_m (by rw [hrb_ac]) (by rw [hrb_ac]; exact hf_m.x22_eq)
      (by rw [hrb_ac]; exact hf_m.x23_eq) (by rw [hrb_ac]; exact hf_m.x24_eq)
      (by rw [hrb_ac]; exact hf_m.x25_eq) (by rw [hrb_ac]; exact hf_m.x26_eq)
      (by rw [hrb_ac]; exact hf_m.x27_eq) (by rw [hrb_ac]; exact hf_m.x28_eq) (by rw [hrb_ac])
  have hx21_ac : rb_ac.x21 = rb0.x21 := by rw [hrb_ac]
  have hx19_ac : rb_ac.x19 = BitVec.ofNat 64 total := by rw [hrb_ac]
  have hx20_ac : rb_ac.x20 = ptr := by rw [hrb_ac]
  have hx0_ac : rb_ac.x0 = ptr := by rw [hrb_ac]
  have hsp_ac : rb_ac.sp = sp' := by rw [hrb_ac]
  have hsp_al_ac : rb_ac.sp.toNat % 16 = 0 := by rw [hsp_ac]; exact hsp'_al
  let heapP := MallocngHeapPAt vg P γ pl
  let azSpec := mallocAllzeropSpec heapP (MallocngBlock γ) ptr total pa' sa'
  have haz_ok : AbiCallOk onExit (pl.symAddr "__malloc_allzerop") ctx azSpec :=
    malloc_allzerop_p_sym_ok_at (vg := vg) (P := P) (γ := γ)
      hpl hplExt hcode_allzerop hsc_ro ptr total pa' sa'
  have hrel_ac : relocSiteAt callocAtom.relocs 0xac =
      some { offset := 0xac, kind := .call26, target := .sym "__malloc_allzerop" true, addend := 0 } := by
    decide +kernel
  have htgt_ac : pl.callTarget callocAtom.id 0xac (.sym "__malloc_allzerop" true) =
      pl.symAddr "__malloc_allzerop" := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hplExt.ven_calloc_allzerop]; rfl
  have hfoldQ : (ptsToU32 (pl.symAddr "__malloc_replaced") .full 0#32 ∗ R_mid) ⊢
      (MallocngBlock γ ptr total ∗ heapP pa' sa') := by
    rw [hpl.sym_malloc_replaced]; dsimp only [R_mid, heapP]
    have hf := mmapOpenHeapSepAt_to_heapPAt (vg := vg) (Q := P) (γ := γ)
      (pl := pl) (retiredIds := retiredIdsQ) (sa := sa') (se := seQ) hinvQ hcapQ hPQ
    refine Entails.trans ?_ (sepConj_mono_right (MallocngBlock γ ptr total) hf)
    unfold mmapOpenHeapSepAt allocMetaStateSepAt; sep_frame
  have hpre_ac :
      (ctx ∗ regsOwn rb_ac ∗
        (ptsToU32 (pl.symAddr "__malloc_replaced") .full 0#32 ∗
          (callocStackFastSep rb0 sp' 4880 ∗ ptsToUninit ptr total ∗ R_mid))) ⊢
      (ctx ∗ regsOwn rb_ac ∗ StackBelow rb_ac.sp 4880 ∗ azSpec.pre rb_ac ∗
        (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsToUninit (sp' + 0x20#64) 16 ∗ ptsToUninit ptr total)) := by
    rw [hsp_ac]; unfold callocStackFastSep; dsimp only [azSpec, mallocAllzeropSpec]
    have hperm :
        (ctx ∗ regsOwn rb_ac ∗
          (ptsToU32 (pl.symAddr "__malloc_replaced") .full 0#32 ∗
            ((ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
              ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
              ptsToUninit (sp' + 0x20#64) 16 ∗ StackBelow sp' 4880) ∗
              ptsToUninit ptr total ∗ R_mid))) =
        ((ptsToU32 (pl.symAddr "__malloc_replaced") .full 0#32 ∗ R_mid) ∗
          (ctx ∗ regsOwn rb_ac ∗ StackBelow sp' 4880 ∗
            ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsToUninit (sp' + 0x20#64) 16 ∗ ptsToUninit ptr total)) := by sep_perm
    rw [hperm]
    exact Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left hx0_ac hfoldQ))
      (Entails.of_eq (by sep_perm))
  refine Reaches.mono_pre hpre_ac ?_
  refine step_atom_call26_frameX30
    (mallocAllzeropSpec_frameX30 heapP (MallocngBlock γ) ptr total pa' sa')
    hcode_calloc hrel_ac (by decide) (by decide) hplExt.ndef_allzerop (by decide +kernel) (by decide)
    hsp_al_ac (Nat.zero_le 4880) (by rw [htgt_ac]; exact haz_ok) fun rb_az hcs_az => ?_
  rw [BitVec.add_assoc, show BitVec.ofNat 64 0xac + 4#64 = 0xb0#64 from rfl]
  have hf_az : CallocFrame rb0 rb_az := CallocFrame.of_call hf_ac hcs_az
  have hx21_az : rb_az.x21 = rb0.x21 := hcs_az.x21_eq.trans hx21_ac
  have hx19_az : rb_az.x19 = BitVec.ofNat 64 total := hcs_az.x19_eq.trans hx19_ac
  have hx20_az : rb_az.x20 = ptr := hcs_az.x20_eq.trans hx20_ac
  dsimp only [azSpec, mallocAllzeropSpec, heapP]
  rw [hsp_ac]
  let R_out : SepProp := MallocngBlock γ ptr total ∗ MallocngHeapPAt vg P γ pl pa' sa'
  refine Reaches.assert_pure (φ := rb_az.x0 = 0#64 ∨ rb_az.x0 = 1#64) (by sep_frame) fun hres => ?_
  have hpost_perm :
      (ctx ∗ regsOwn rb_az ∗ StackBelow sp' 4880 ∗
        (⌜rb_az.x0 = 0#64 ∨ rb_az.x0 = 1#64⌝ ∗ MallocngBlock γ ptr total ∗
          MallocngHeapPAt vg P γ pl pa' sa') ∗
        (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsToUninit (sp' + 0x20#64) 16 ∗ ptsToUninit ptr total)) ⊢
      (ctx ∗ regsOwn rb_az ∗ callocStackFastSep rb0 sp' (4928 - 48) ∗
        ptsToUninit ptr total ∗ R_out) := by
    unfold callocStackFastSep; dsimp only [R_out]; sep_frame
  refine Reaches.mono_pre hpost_perm ?_
  rcases hres with hx0_az | hx1_az
  · -- Branch `rb_az.x0 = 0#64`: `cbz w0, 0x38` is taken -> `step_calloc_clear_38` + forget zeros!
    have hrb_az : rb_az = { rb_az with x0 := 0#64 } := by
      rw [AtomSep.MachineRegs.eta_eq rb_az, hx0_az]
    rw [hrb_az]
    sym_branch _hcbz_az
    refine reaches_bind_regs_calloc fun rb_38 hrb_38 => ?_
    have hf_38 : CallocFrame rb0 rb_38 :=
      CallocFrame.of_simd_eq hf_az (by rw [hrb_38]; exact hf_az.sp_eq)
        (by rw [hrb_38]; exact hf_az.x22_eq) (by rw [hrb_38]; exact hf_az.x23_eq)
        (by rw [hrb_38]; exact hf_az.x24_eq) (by rw [hrb_38]; exact hf_az.x25_eq)
        (by rw [hrb_38]; exact hf_az.x26_eq) (by rw [hrb_38]; exact hf_az.x27_eq)
        (by rw [hrb_38]; exact hf_az.x28_eq) (by rw [hrb_38])
    refine Reaches.bupd_post (Reaches.mono_post ?_
      (step_calloc_clear_38 (cap := 4928) (R := R_out)
        hcode_calloc hplExt.ven_calloc_memset1 hplExt.ven_calloc_memset2 hmemset
        hsp0 hsp48 (by decide) hptr_nz hptr_64 hf_38
        (by rw [hrb_38]; exact hx21_az) (by rw [hrb_38]; exact hx19_az) (by rw [hrb_38]; exact hx20_az)))
    intro retPc
    dsimp only [callocClearPost, R_out]
    refine Entails.trans ?_ (bupd_frame_l (⌜retPc = rb0.x30⌝) _)
    refine sepConj_mono_right _ (Entails.trans (sepExists_mono fun rb' => ?_) (bupd_sepExists _))
    refine Entails.trans ?_ (bupd_frame_l (⌜CalleeSavedPreserved rb0 rb'⌝) _)
    refine sepConj_mono_right _ (Entails.trans ?_ (bupd_frame_l (regsOwn rb') _))
    refine sepConj_mono_right _ (Entails.trans ?_ (bupd_frame_l (StackBelow rb0.sp 4928) _))
    refine sepConj_mono_right _ ?_
    refine pure_sepConj_elim_left fun hx0' => ?_
    rw [hx0']
    have hu : ptsTo ptr .full (List.replicate total 0#8) ⊢ |==> ptsToUninit ptr total := by
      simpa [List.length_replicate] using ptsTo_uninit_of_full ptr (List.replicate total 0#8)
    have hbody : (ptsTo ptr .full (List.replicate total 0#8) ∗
        (MallocngBlock γ ptr total ∗ MallocngHeapPAt vg P γ pl pa' sa')) ⊢
        |==> (⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + total ≤ USER_VA_LIMIT ∧
            ptr.toNat + total ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr total ∗ MallocngBlock γ ptr total ∗ MallocngHeapPAt vg P γ pl pa' sa') := by
      refine Entails.trans (Entails.trans (sepConj_mono_left _ hu) (bupd_frame_r _ _)) (bupd_mono ?_)
      exact pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ (Entails.of_eq (by sep_perm))
    exact hbody
  · -- Branch `rb_az.x0 = 1#64`: `cbz w0, 0x38` falls through to `+0xb4 .. +0xc0`!
    have hrb_az : rb_az = { rb_az with
        sp := sp', x0 := 1#64, x19 := BitVec.ofNat 64 total, x20 := ptr, x21 := rb0.x21 } := by
      rw [AtomSep.MachineRegs.eta_eq rb_az, hf_az.sp_eq, hx1_az, hx19_az, hx20_az, hx21_az]
    have hsp_back : sp' + 0x30#64 = rb0.sp := BitVec.sub_add_cancel rb0.sp 0x30#64
    have hpre_b4 :
        (ctx ∗ regsOwn rb_az ∗ callocStackFastSep rb0 sp' (4928 - 48) ∗ ptsToUninit ptr total ∗ R_out) =
        (ctx ∗ regsOwn rb_az ∗
          ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          (ptsToUninit (sp' + 0x20#64) 16 ∗ StackBelow sp' 4880) ∗
          ptsToUninit ptr total ∗ R_out) := by
      unfold callocStackFastSep; sep_perm
    rw [hpre_b4, hrb_az]
    sym_branch _hcbz_az
    sym_steps 3
    rw [hsp_back]
    refine reaches_bind_regs_calloc fun rb_ret hrb_ret => ?_
    refine Reaches.bupd_left
      (Q := ctx ∗ regsOwn rb_ret ∗ StackBelow rb0.sp 4928 ∗ ptsToUninit ptr total ∗ R_out) ?_ ?_
    · have hstk := calloc_stack48_reclaim rb0 hsp48
      refine Entails.trans
        (Entails.of_eq (show (ctx ∗ regsOwn rb_ret ∗
            ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsToUninit (sp' + 0x20#64) 16 ∗ StackBelow sp' 4880 ∗
            ptsToUninit ptr total ∗ R_out) =
          ((ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsToUninit (sp' + 0x20#64) 16 ∗ StackBelow sp' 4880) ∗
            (ctx ∗ regsOwn rb_ret ∗ ptsToUninit ptr total ∗ R_out)) by sep_perm)) ?_
      refine Entails.trans (Entails.trans (sepConj_mono_left _ hstk) (bupd_frame_r _ _)) (bupd_mono ?_)
      exact Entails.of_eq (by sep_perm)
    · rw [hrb_ret]
      dsimp only [R_out]
      sym_ret

/-! ## 2. Public `cli_rust_alloc_zeroed_uninit` Exports (Shared with `Cli.LinkExtProtocol`) -/

/-- `onExit`-polymorphic raw `.gib2` uninitialized `___rust_alloc_zeroed` contract over
`LibsignalCliCoreNoMlKemNoMainLoaded`. -/
theorem cli_rust_alloc_zeroed_uninit_core_raw_noMlKem_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hcore : ctx ⊢ LibsignalCliCoreNoMlKemNoMainLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hcli : ctx ⊢ CliAllLoadedCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2RawOnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Ctx) :
    let m := cliMkMallocngGib2RawOnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    ∀ pa sa : Nat,
      AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa cliCallocStack) := by
  intro m pa sa
  have hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl :=
    Entails.trans hcore (by dsimp only [LibsignalCliCoreNoMlKemNoMainLoaded]; sep_frame)
  have hshim : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc19_rust_alloc_zeroedAtom pl :=
    Entails.trans hrt_ctx (by dsimp only [RuntimeLoadedCtx]; sep_frame)
  have hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom pl :=
    Entails.trans hrt_ctx (by dsimp only [RuntimeLoadedCtx]; sep_frame)
  have hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec := by
    have hmset : ctx ⊢ CodeAtomLoaded memsetAtom pl :=
      Entails.trans hcli (by dsimp only [CliAllLoadedCtx]; sep_frame)
    intro rb cap hsp hcap
    refine Reaches.mono_pre (sepConj_mono hmset Entails.rfl) ?_
    exact memset_uninit_sym_ok hfull.extra.sym_memset rb cap hsp hcap
  have hext : ctx ⊢ MallocngExtCodeCtx pl :=
    Entails.trans hcli (by dsimp only [CliAllLoadedCtx]; sep_frame)
  have hcode_c : ctx ⊢ CodeAtomLoaded callocAtom pl :=
    Entails.trans hext (by dsimp only [MallocngExtCodeCtx]; sep_frame)
  have hcode_az : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl :=
    Entails.trans hext (by dsimp only [MallocngExtCodeCtx]; sep_frame)
  have hm_malloc : AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocNonOomSpec (MallocngHeapPAt .gib2 Gib2IfacePred γ pl) (MallocngBlock γ) pa sa 4880) :=
    fun rb cap hsp hcap => Reaches.mono_pre (sepConj_mono hm Entails.rfl)
      (m.malloc_ok pa sa rb cap hsp hcap)
  have hcalloc := calloc_uninit_sym_ok_at (vg := .gib2) (P := Gib2IfacePred) (γ := γ)
    hfull.mallocng hfull.cliAll.mallocngExt
    (MallocngDepsIfaceAt.ofMuslAllocDeps
      (cliMuslAllocDepsGib2 onExit hfull.cliAll hfull.extra.sym_errno))
    hm hcode_c hcode_az hmemset pa sa hm_malloc
  refine rust_alloc_zeroed_of_callocCustom_shim_ok
    hfull.runtime.sym_rust_alloc_zeroed hfull.runtime.sym_rdl_alloc_zeroed
    hshim hrdl (by decide) (by decide) (by decide)
    hfull.runtime.ven_rust_alloc_zeroed hfull.runtime.ven_rdl_alloc_zeroed
    (by decide : Nat.max 48 4928 ≤ cliCallocStack)
    (fun rb => ?_) (fun rb rb' => ?_) hcalloc
  · dsimp only [rdlAllocSpec]
    rw [Nat.mul_one]
    refine pure_sepConj_elim_left fun ⟨h1, hmax, hal16, halreq, hpc, hsc⟩ => ?_
    exact pure_sepConj_intro_left ⟨hal16, halreq⟩
      (pure_sepConj_intro_left ⟨h1, hmax, hpc, hsc⟩ Entails.rfl)
  · dsimp only [rdlAllocSpec]
    rw [Nat.mul_one]
    exact Entails.rfl

/-- `onExit`-polymorphic uninitialized `___rust_alloc_zeroed` contract over
`LibsignalCliCoreNoMlKemNoMainLoaded` + `CliAllLoadedCtx` + `m.Ctx`. -/
theorem cli_rust_alloc_zeroed_uninit_core_noMlKem_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hcore : ctx ⊢ LibsignalCliCoreNoMlKemNoMainLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hcli : ctx ⊢ CliAllLoadedCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Ctx) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    ∀ pa sa : Nat,
      AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa cliCallocStack) := by
  intro m pa sa
  exact abiCallOk_frame_conseq (cliShaHwStorageInv pl)
    (cli_rust_alloc_zeroed_uninit_core_raw_noMlKem_ok hfull i sp0 γ hcore hcli hm pa sa)
    (Nat.le_refl _)
    (fun _ => by dsimp only [rdlAllocSpec, m, cliMkMallocngGib2OnExit, mallocngWithFrame]; sep_perm)
    (fun _ _ => by dsimp only [rdlAllocSpec, m, cliMkMallocngGib2OnExit, mallocngWithFrame]; sep_perm)

/-- `onExit`-polymorphic wrapper for `cli_rust_alloc_zeroed_uninit_core_noMlKem_ok` from
`CliNonProtocolNoMlKemLoaded`. -/
theorem cli_rust_alloc_zeroed_uninit_of_nonProtocolNoMlKem {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Ctx) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    ∀ pa sa : Nat,
      AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa cliCallocStack) :=
  cli_rust_alloc_zeroed_uninit_core_noMlKem_ok hfull i sp0 γ
    (noMlKem_to_core hstat) (noMlKem_to_cliAll hstat) hm

/-- Raw `.gib2` uninitialized `___rust_alloc_zeroed` contract on `cliMkMallocngGib2Raw`. -/
theorem cli_rust_alloc_zeroed_uninit_core_raw_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hcore : ctx ⊢ LibsignalCliCoreLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hcli : ctx ⊢ CliAllLoadedCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2Raw (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2Raw (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    ∀ pa sa : Nat,
      AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa cliCallocStack) :=
  cli_rust_alloc_zeroed_uninit_core_raw_noMlKem_ok hfull i sp0 γ
    (libsignalCliCoreLoaded_to_noMlKemNoMain hcore) hcli hm

/-- Uninitialized `___rust_alloc_zeroed` contract over `LibsignalCliCoreLoaded` + `CliAllLoadedCtx` +
`m.Ctx` (for `Cli/Top.lean`, `Cli/LinkExtSpqr`, and `Cli/LinkExtProtocol`). -/
theorem cli_rust_alloc_zeroed_uninit_core_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hcore : ctx ⊢ LibsignalCliCoreLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hcli : ctx ⊢ CliAllLoadedCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    ∀ pa sa : Nat,
      AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa cliCallocStack) :=
  cli_rust_alloc_zeroed_uninit_core_noMlKem_ok hfull i sp0 γ
    (libsignalCliCoreLoaded_to_noMlKemNoMain hcore) hcli hm

/-- Convenience wrapper for `cli_rust_alloc_zeroed_uninit_core_ok` from `CliNonProtocolLoaded`. -/
theorem cli_rust_alloc_zeroed_uninit_of_nonProtocol {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    ∀ pa sa : Nat,
      AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa cliCallocStack) :=
  cli_rust_alloc_zeroed_uninit_of_nonProtocolNoMlKem hfull i sp0 γ
    (nonProtocol_to_noMlKem hstat) hm

/-- Convenience wrapper for `cli_rust_alloc_zeroed_uninit_core_ok` from `LibsignalCliStaticLoaded`. -/
theorem cli_rust_alloc_zeroed_uninit_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    ∀ pa sa : Nat,
      AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa cliCallocStack) :=
  cli_rust_alloc_zeroed_uninit_core_ok hfull i Q sp0 γ
    (libsignalCliStaticLoaded_to_core hstat) (libsignalCliStaticLoaded_to_cliAll hstat) hm

end LibsignalBinary.Proofs.Cli.LinkExtSpqrCallocUninit
