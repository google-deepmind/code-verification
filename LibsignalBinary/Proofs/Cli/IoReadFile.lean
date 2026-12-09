/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Runtime.FileIo
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy

/-!
# `libsignal_cli_io::read_file` Bounded Read Loop (`LibsignalBinary.Proofs.Cli.IoReadFile`)

Verifies the geometric capacity-doubling and bounded `read` loop (`ioReadFileAtom + 0xd8`) for
existing files in `libsignal_cli_io::read_file` ([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false
public section
namespace LibsignalBinary.Proofs.Cli.IoReadFile

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails AbiCallOk CodeAtomLoaded Dfrac MachineRegs StackBelow
  CalleeSavedPreserved regsOwn ptsTo ptsToU64 ptsToUninit fdOwn fdCredit fsEntries cStringOfBytes
  Reaches)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyAtom memcpy_uninit_sym_ok)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx
  rust_alloc_in_runtime_ctx rust_realloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Runtime.FileIo (musl_close_in_runtime_ctx)
open LibsignalBinary.Proofs.Cli.IoBase (ioReadFileAtom IoPlacement IoLoadedCtx
  musl_read_file_sym_ok io_finish_grow_u8_fresh_atom_ok io_finish_grow_u8_realloc_atom_ok)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP IO_STEP_SLOTS IO_CALL_PHYS
  IO_CALL_SLOTS remGrowPhys remGrowPhys_step remGrowSteps remGrowSteps_step file_cap_le_max_malloc_req
  mallocSlotsCost_le_io_step reallocSlotsCost_le_io_step RustVecU8Buf rustVecU8Buf_zero_pure
  rustVecU8Buf_fresh_intro rustVecU8Buf_realloc_intro rustVecU8Buf_append_intro chunk_read_to_uninit4096
  reaches_bupd_focus reaches_extract_pure reaches_open_vec_buf reaches_dealloc_vec_buf readFileExistingSpec
  reaches_inspect_regs bv_sub_of_le64 bv_min_if64 bv_add_nat64 bv_shl1_nat64
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append ze32_zero_orr
  fd_slt_zero_false ptsTo_leBytes64_pair out24_to_uninit SimdUntouchedCs simdUntouchedCs_trans
  readSavedFrame sp_minus_128_sret_props)

attribute [local simp] readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append ze32_zero_orr

abbrev rdDesc (pathBytes : List (BitVec 8)) (cloexec : Bool) (off : Nat) : FdEntry :=
  { path := cStringOfBytes pathBytes, accMode := .rdonly, append := false,
    cloexec := cloexec, offset := off }

private theorem drop_length_append {α : Type} (a b : List α) : (a ++ b).drop a.length = b := by
  induction a with | nil => rfl | cons _ _ ih => simp [ih]

/-- Geometric capacity-doubling loop at `ioReadFileAtom + 0x12c` (`+ 300#64`). -/
private theorem read_file_dbl_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded ioReadFileAtom pl) (cap needed : Nat) (spF : BitVec 64)
    (hspF_al : spF.toNat % 16 = 0) (hcap_lt : cap < needed) (hneed_le : needed ≤ FILE_CAP) :
    ∀ (fuel cur : Nat) (rbD : MachineRegs),
      needed - cur ≤ fuel → 4096 ≤ cur → cur ≤ 2 * FILE_CAP → (cur = cap ∨ 2 * cap ≤ cur) →
      rbD.sp = spF → rbD.x8 = BitVec.ofNat 64 cur → rbD.x27 = BitVec.ofNat 64 needed →
      (∀ (finalCur : Nat) (rbOut : MachineRegs),
        needed ≤ finalCur → 4096 ≤ finalCur → finalCur ≤ 2 * FILE_CAP → 2 * cap ≤ finalCur →
        rbOut.sp = spF → rbOut.x9 = BitVec.ofNat 64 finalCur →
        rbOut.x19 = rbD.x19 → rbOut.x20 = rbD.x20 → rbOut.x21 = rbD.x21 →
        rbOut.x23 = rbD.x23 → rbOut.x24 = rbD.x24 → rbOut.x25 = rbD.x25 →
        rbOut.x26 = rbD.x26 → rbOut.x27 = rbD.x27 → rbOut.x28 = rbD.x28 →
        rbOut.x29 = rbD.x29 → rbOut.x0 = rbD.x0 → rbOut.simd = rbD.simd →
        Reaches onExit (pl.atomAddr ioReadFileAtom.id + 316#64)
          (ctx ∗ regsOwn rbOut ∗ rest) post) →
      Reaches onExit (pl.atomAddr ioReadFileAtom.id + 300#64)
        (ctx ∗ regsOwn rbD ∗ rest) post := by
  have hfc_val : FILE_CAP = 2097152 := rfl
  intro fuel; induction fuel with
  | zero =>
    intro cur rbD hfuel h4096 hcur_hi hcap_or hspD hx8 hx27 hk
    have hcur64 : cur < 2 ^ 64 := by omega
    have hneed64 : needed < 2 ^ 64 := by omega
    have hrb_eq : rbD = { rbD with sp := spF, x8 := BitVec.ofNat 64 cur, x27 := BitVec.ofNat 64 needed } := by
      cases rbD; dsimp only at hspD hx8 hx27; subst hspD hx8 hx27; rfl
    rw [show regsOwn rbD = regsOwn _ from congrArg regsOwn hrb_eq]; clear hrb_eq
    sym_steps 3; sym_branch hbr_lo
    · exfalso; simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hcur64, Nat.mod_eq_of_lt hneed64] at hbr_lo; omega
    · refine reaches_inspect_regs fun rbOut hrbOut =>
        hk cur rbOut (by omega) h4096 hcur_hi (by rcases hcap_or with rfl | h <;> omega)
          (by rw [hrbOut]) (by rw [hrbOut]) (by rw [hrbOut]) (by rw [hrbOut]) (by rw [hrbOut]) (by rw [hrbOut])
          (by rw [hrbOut]) (by rw [hrbOut]) (by rw [hrbOut]) (by rw [hrbOut]; exact hx27.symm)
          (by rw [hrbOut]) (by rw [hrbOut]) (by rw [hrbOut]) (by rw [hrbOut])
  | succ fuel ih =>
    intro cur rbD hfuel h4096 hcur_hi hcap_or hspD hx8 hx27 hk
    have hcur64 : cur < 2 ^ 64 := by omega
    have hcur2_64 : 2 * cur < 2 ^ 64 := by omega
    have hneed64 : needed < 2 ^ 64 := by omega
    have hrb_eq : rbD = { rbD with sp := spF, x8 := BitVec.ofNat 64 cur, x27 := BitVec.ofNat 64 needed } := by
      cases rbD; dsimp only at hspD hx8 hx27; subst hspD hx8 hx27; rfl
    rw [show regsOwn rbD = regsOwn _ from congrArg regsOwn hrb_eq]; clear hrb_eq
    sym_steps 3; sym_branch hbr_lo
    · simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hcur64, Nat.mod_eq_of_lt hneed64] at hbr_lo
      refine reaches_inspect_regs fun rbNext hrbNext => ?_
      have hx8_shl : rbNext.x8 = BitVec.ofNat 64 (2 * cur) := by
        rw [hrbNext]; dsimp only
        change (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then BitVec.ofNat 64 cur <<< 1 else _) = _
        have hcond : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true := rfl
        rw [hcond]; simp only [↓reduceIte, bv_shl1_nat64 hcur2_64]
      exact ih (2 * cur) rbNext (by omega) (by omega) (by omega) (.inr (by rcases hcap_or with rfl | h <;> omega))
        (by rw [hrbNext]) hx8_shl (by rw [hrbNext])
        (fun finalCur rbOut h1 h2 h3 h4 hspO hx9O h19 h20 h21 h23 h24 h25 h26 h27 h28 h29 h0 hsimd =>
          hk finalCur rbOut h1 h2 h3 h4 hspO hx9O
            (h19.trans (by rw [hrbNext])) (h20.trans (by rw [hrbNext])) (h21.trans (by rw [hrbNext]))
            (h23.trans (by rw [hrbNext])) (h24.trans (by rw [hrbNext])) (h25.trans (by rw [hrbNext]))
            (h26.trans (by rw [hrbNext])) (h27.trans (by rw [hrbNext]; exact hx27.symm))
            (h28.trans (by rw [hrbNext])) (h29.trans (by rw [hrbNext]))
            (h0.trans (by rw [hrbNext])) (hsimd.trans (by rw [hrbNext])))
    · simp only [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hcur64, Nat.mod_eq_of_lt hneed64] at hbr_lo
      refine reaches_inspect_regs fun rbOut hrbOut =>
        hk cur rbOut (by omega) h4096 hcur_hi (by rcases hcap_or with rfl | h <;> omega)
          (by rw [hrbOut]) (by rw [hrbOut]) (by rw [hrbOut]) (by rw [hrbOut]) (by rw [hrbOut]) (by rw [hrbOut])
          (by rw [hrbOut]) (by rw [hrbOut]) (by rw [hrbOut]) (by rw [hrbOut]; exact hx27.symm)
          (by rw [hrbOut]) (by rw [hrbOut]) (by rw [hrbOut]) (by rw [hrbOut])

private theorem read_file_close_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr pathPtr : BitVec 64) (dqFs dqPath : Dfrac) (entries : FsPath → Option FsEntry)
    (pathBytes content : List (BitVec 8)) (fd physAvail slotsAvail off : Nat) (cloexec : Bool)
    (sretRest : SepProp) (rb rbC : MachineRegs) (hpl : IoPlacement pl)
    (hctx : ctx ⊢ IoLoadedCtx pl) (hsp_align : rb.sp.toNat % 16 = 0)
    (hsp_bound : 8320 ≤ rb.sp.toNat) (hfd_ge : 3 ≤ fd) (hfd_lt : fd < FsState.maxOpenFds)
    (hspC : rbC.sp = rb.sp - 8320#64) (h19C : rbC.x19 = BitVec.ofNat 64 fd)
    (hcsC : SimdUntouchedCs rb rbC)
    (hpost : (fdCredit 1 ∗ fsEntries dqFs entries ∗ ptsTo pathPtr dqPath pathBytes ∗ sretRest) ⊢
      (readFileExistingSpec m sretPtr pathPtr dqFs dqPath entries pathBytes content
        physAvail slotsAvail).post rb rb) :
    Reaches onExit (pl.atomAddr ioReadFileAtom.id + 500#64)
      (ctx ∗ regsOwn rbC ∗ StackBelow (rb.sp - 8320#64)
          (112 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)) ∗
        ptsToUninit (rb.sp - 8320#64) 4096 ∗ ptsToUninit ((rb.sp - 8320#64) + 4096#64) 4096 ∗
        ptsToUninit (rb.sp - 128#64) 32 ∗ readSavedFrame rb ∗
        fdOwn (BitVec.ofNat 64 fd) .full (rdDesc pathBytes cloexec off) ∗
        fsEntries dqFs entries ∗ ptsTo pathPtr dqPath pathBytes ∗ sretRest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ AtomSep.sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb.sp (8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)) ∗
          (readFileExistingSpec m sretPtr pathPtr dqFs dqPath entries pathBytes content
            physAvail slotsAvail).post rb rb') := by
  have hcode : ctx ⊢ CodeAtomLoaded ioReadFileAtom pl := Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  have hrt : ctx ⊢ RuntimeLoadedCtx pl := Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  have hven_close := hpl.ven_read_file_close
  have ⟨hfd_slt, hfd_ze, _⟩ := fd_slt_zero_false hfd_lt
  have hfd_nat : (BitVec.ofNat 64 fd).toNat = fd := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [FsState.maxOpenFds] at hfd_lt; omega)]
  have hspF_al : (rb.sp - 8320#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]
    change (rb.sp.toNat - 8320) % 16 = 0; omega
  have hrbC_eq : rbC = { rbC with sp := rb.sp - 8320#64, x19 := BitVec.ofNat 64 fd } := by
    cases rbC; dsimp only at hspC h19C; subst hspC h19C; rfl
  rw [show regsOwn rbC = regsOwn _ from congrArg regsOwn hrbC_eq]; clear hrbC_eq
  sym_steps 1; simp only [ze32_zero_orr, hfd_ze]
  have hstack_cl : 48 ≤ 112 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed) := by omega
  have _hcl1 : 3 ≤ (BitVec.ofNat 64 fd).toNat := by rw [hfd_nat]; exact hfd_ge
  have _hcl2 : (BitVec.ofNat 64 fd).toNat < FsState.maxOpenFds := by rw [hfd_nat]; exact hfd_lt
  sym_call (musl_close_in_runtime_ctx (onExit := onExit) (BitVec.ofNat 64 fd)
    (rdDesc pathBytes cloexec off) hpl.runtime hrt)
  have hcs_cl : SimdUntouchedCs rb rb_ret := simdUntouchedCs_trans hcs hcsC
  refine reaches_inspect_regs fun rbEnd hrbEnd => ?_
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rbEnd ∗ StackBelow (rb.sp - 8320#64)
      (112 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)) ∗
    ptsToUninit (rb.sp - 8320#64) 4096 ∗ ptsToUninit ((rb.sp - 8320#64) + 4096#64) 4096 ∗
    ptsToUninit (rb.sp - 128#64) 32 ∗ readSavedFrame rb ∗
    (readFileExistingSpec m sretPtr pathPtr dqFs dqPath entries
      pathBytes content physAvail slotsAvail).post rb rb)
    (by sep_cancel; exact Entails.trans (by sep_perm) hpost) ?_
  have hrbE_eq : rbEnd = { rbEnd with sp := rb.sp - 8320#64 } := by
    have hs : rbEnd.sp = rb.sp - 8320#64 := by rw [hrbEnd]
    cases rbEnd; dsimp only at hs; subst hs; rfl
  rw [show regsOwn rbEnd = regsOwn _ from congrArg regsOwn hrbE_eq]; clear hrbE_eq
  dsimp only [readSavedFrame, readFileExistingSpec]; sym_steps 9; sym_stack_free
  have ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩ : SimdUntouchedCs rb rbEnd := by
    rw [hrbEnd]; exact hcs_cl
  sym_ret

set_option maxHeartbeats 400000 in
/-- Main bounded file-read loop at `ioReadFileAtom + 0xd8` (`+ 216#64`). -/
theorem read_file_existing_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr pathPtr : BitVec 64) (dqFs dqPath : Dfrac)
    (entries : FsPath → Option FsEntry) (pathBytes content : List (BitVec 8))
    (fd physAvail slotsAvail : Nat) (cloexec : Bool) (rb : MachineRegs)
    (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_align : rb.sp.toNat % 16 = 0) (hsp_bound : 8320 ≤ rb.sp.toNat)
    (hsret_nz : sretPtr ≠ 0#64) (hsret_al : sretPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hnorm_ne : (normalizePath (cStringOfBytes pathBytes)).isEmpty = false)
    (hentries : entries (normalizePath (cStringOfBytes pathBytes)) = some (.file content))
    (hfd_ge : 3 ≤ fd) (hfd_lt : fd < FsState.maxOpenFds) :
    let spF := rb.sp - 8320#64
    let chunkPtr := spF + 4096#64
    let stackRem := 112 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)
    let postGoal : BitVec 64 → SepProp := fun pc' => ⌜pc' = rb.x30⌝ ∗ AtomSep.sepExists fun rb' =>
      ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp (8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)) ∗
        (readFileExistingSpec m sretPtr pathPtr dqFs dqPath entries pathBytes content
          physAvail slotsAvail).post rb rb'
    ∀ (remFuel : Nat) (acc rem : List (BitVec 8)) (cap physCur slotsCur : Nat) (ptr : BitVec 64) (rbL : MachineRegs),
      FILE_CAP + 1 - acc.length ≤ remFuel → content = acc ++ rem → acc.length ≤ cap → cap ≤ FILE_CAP →
      (cap = 0 ∨ 4096 ≤ cap) → physAvail - IO_CALL_PHYS + remGrowPhys FILE_CAP cap ≤ physCur →
      slotsAvail - IO_CALL_SLOTS + remGrowSteps FILE_CAP cap * IO_STEP_SLOTS ≤ slotsCur →
      rbL.sp = spF → rbL.x19 = BitVec.ofNat 64 fd → rbL.x20 = ptr → rbL.x21 = BitVec.ofNat 64 cap →
      rbL.x23 = BitVec.ofNat 64 (min (FILE_CAP + 1 - acc.length) 4096) → rbL.x24 = sretPtr →
      rbL.x25 = 4096#64 → rbL.x26 = BitVec.ofNat 64 FILE_CAP → rbL.x28 = BitVec.ofNat 64 acc.length →
      rbL.x29 = rb.sp - 96#64 → SimdUntouchedCs rb rbL →
      Reaches onExit (pl.atomAddr ioReadFileAtom.id + 216#64)
        (ctx ∗ regsOwn rbL ∗ StackBelow spF stackRem ∗ ptsToUninit spF 4096 ∗ ptsToUninit chunkPtr 4096 ∗
          ptsToUninit (rb.sp - 128#64) 24 ∗ ptsToUninit (rb.sp - 104#64) 8 ∗ readSavedFrame rb ∗
          ptsToUninit sretPtr 24 ∗ RustVecU8Buf m.Block cap ptr acc ∗
          fdOwn (BitVec.ofNat 64 fd) .full (rdDesc pathBytes cloexec acc.length) ∗
          fsEntries dqFs entries ∗ ptsTo pathPtr dqPath pathBytes ∗ m.Heap physCur slotsCur) postGoal := by
  have hcode : ctx ⊢ CodeAtomLoaded ioReadFileAtom pl := Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  have hrt : ctx ⊢ RuntimeLoadedCtx pl := Entails.trans hctx (by unfold IoLoadedCtx; sep_cancel)
  have hmemcpy_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl := Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven_read := hpl.ven_read_file_read; have hven_memcpy := hpl.ven_read_file_memcpy
  have hven_fg := hpl.ven_read_file_fg; have hven_dealloc := hpl.ven_read_file_dealloc
  have ⟨hfd_slt, hfd_ze, _⟩ := fd_slt_zero_false hfd_lt
  have hfd_nat : (BitVec.ofNat 64 fd).toNat = fd := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [FsState.maxOpenFds] at hfd_lt; omega)]
  have ⟨hout_nz, hout_al, hout_bnd, hchunk_bnd0⟩ := sp_minus_128_sret_props hsp_align (by omega)
  have hfc_val : FILE_CAP = 2097152 := rfl
  intro spF chunkPtr stackRem postGoal
  have hspF_al : spF.toNat % 16 = 0 := by
    dsimp only [spF]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]
    change (rb.sp.toNat - 8320) % 16 = 0; omega
  have hchunk_bnd : chunkPtr.toNat + 4096 ≤ 2 ^ 64 := by
    have heq : chunkPtr = rb.sp - 4224#64 := by
      dsimp only [chunkPtr, spF]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    rw [heq]; exact hchunk_bnd0
  have hx29_sub32 : (rb.sp - 96#64) - 32#64 = rb.sp - 128#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hout32_merge : ptsToUninit (rb.sp - 128#64) 32 =
      (ptsToUninit (rb.sp - 128#64) 24 ∗ ptsToUninit (rb.sp - 104#64) 8) := by
    simpa [show (rb.sp - 128#64) + BitVec.ofNat 64 24 = rb.sp - 104#64 from by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] using
      AtomSep.ptsToUninit_add (addr := rb.sp - 128#64) (m := 24) (n := 8) (by decide)
  intro remFuel; induction remFuel with
  | zero => intro acc _ cap _ _ _ _ hfuel _ hacc_cap hcap_max; exfalso; omega
  | succ fuel ih =>
    intro acc rem cap physCur slotsCur ptr rbL hfuel hcontent hacc_cap hcap_max hcap_ge
      hphys hslots hspL hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx28 hx29 hcsL
    let want := min (FILE_CAP + 1 - acc.length) 4096
    have hwant_pos : 1 ≤ want := by dsimp only [want]; omega
    have hwant_le4096 : want ≤ 4096 := Nat.min_le_right _ _
    have hwant64 : want < 2 ^ 64 := by omega
    have hwant_toNat : (BitVec.ofNat 64 want).toNat = want := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwant64]
    have hrbL_eq : rbL = { rbL with
        sp := spF, x19 := BitVec.ofNat 64 fd, x20 := ptr, x21 := BitVec.ofNat 64 cap,
        x23 := BitVec.ofNat 64 want, x24 := sretPtr, x25 := 4096#64,
        x26 := BitVec.ofNat 64 FILE_CAP, x28 := BitVec.ofNat 64 acc.length,
        x29 := rb.sp - 96#64 } := by
      cases rbL
      dsimp only [want] at hspL hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx28 hx29 ⊢
      subst hspL hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx28 hx29; rfl
    rw [show regsOwn rbL = regsOwn _ from congrArg regsOwn hrbL_eq]; clear hrbL_eq
    rw [show ptsToUninit chunkPtr 4096 = (ptsToUninit chunkPtr (BitVec.ofNat 64 want).toNat ∗
         ptsToUninit (chunkPtr + BitVec.ofNat 64 want) (4096 - want)) from by
      rw [hwant_toNat]; conv => lhs; rw [show (4096 : Nat) = want + (4096 - want) from by omega]
      exact AtomSep.ptsToUninit_add (by omega)]
    sym_steps 3; simp only [ze32_zero_orr, hfd_ze]
    have hstack_read : 32 ≤ stackRem := by dsimp only [stackRem]; omega
    have _hr1 : 3 ≤ (BitVec.ofNat 64 fd).toNat := by rw [hfd_nat]; exact hfd_ge
    have _hr2 : (BitVec.ofNat 64 fd).toNat < FsState.maxOpenFds := by rw [hfd_nat]; exact hfd_lt
    have _hr3 : acc.length + (BitVec.ofNat 64 want).toNat ≤ MAX_LFS_FILESIZE := by
      rw [hwant_toNat]; dsimp [MAX_LFS_FILESIZE]; omega
    have _hr4 : (BitVec.ofNat 64 want).toNat ≤ MAX_RW_COUNT := by
      rw [hwant_toNat]; exact Nat.le_trans hwant_le4096 (by decide)
    have _hr5 : BitVec.ofNat 64 want = 0#64 → (spF + 4096#64).toNat ≤ USER_VA_LIMIT := by
      intro hz; have h0 := congrArg BitVec.toNat hz; rw [hwant_toNat] at h0
      change want = 0 at h0; omega
    sym_call (musl_read_file_sym_ok (onExit := onExit) (BitVec.ofNat 64 fd) dqFs
      (rdDesc pathBytes cloexec acc.length) entries content hpl hctx)
    rw [hwant_toNat, show spF + 4096#64 = chunkPtr from rfl]
    have hdrop : content.drop acc.length = rem := by rw [hcontent]; exact drop_length_append acc rem
    simp only [hdrop]; let chunk := rem.take want; rw [show rem.take want = chunk from rfl]
    have hchunk_le_want : chunk.length ≤ want := by
      dsimp only [chunk]; rw [List.length_take]; exact Nat.min_le_left _ _
    have hchunk64 : chunk.length < 2 ^ 64 := by omega
    have hchunk_off : spF + BitVec.ofNat 64 (4096 + chunk.length) =
        chunkPtr + BitVec.ofNat 64 chunk.length := by
      dsimp only [chunkPtr]
      rw [BitVec.add_assoc, show (4096#64 : BitVec 64) = BitVec.ofNat 64 4096 from rfl,
          bv_add_nat64 (by omega)]
    have hrd_fold : rdDesc pathBytes cloexec (acc.length + chunk.length) =
        { path := cStringOfBytes pathBytes, accMode := .rdonly, append := false,
          cloexec := cloexec, offset := acc.length + chunk.length } := rfl
    rw [hchunk_off, ← hrd_fold]
    have hcs_r : SimdUntouchedCs rb rb_ret := simdUntouchedCs_trans hcs hcsL
    refine reaches_extract_pure (P := ⌜rb_ret.x0 = BitVec.ofNat 64 chunk.length⌝)
      (by sep_cancel; exact Entails.rfl) Entails.rfl fun hx0_r => ?_
    have hfold_chunk := chunk_read_to_uninit4096 chunkPtr chunk hchunk_le_want hwant_le4096
    sym_branch hbr_eof
    · rw [hx0_r, beq_iff_eq] at hbr_eof
      have hlen0 : chunk.length = 0 := by
        have hz := congrArg BitVec.toNat hbr_eof
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hchunk64] at hz; exact hz
      have hrem_nil : rem = [] := by
        cases rem with | nil => rfl | cons _ _ =>
          dsimp only [chunk, want] at hlen0; rw [List.length_take, List.length_cons] at hlen0; omega
      have hcont_eq : content = acc := by rw [hcontent, hrem_nil, List.append_nil]
      have hcont_le : content.length ≤ FILE_CAP := by rw [hcont_eq]; omega
      have hsret_split : ptsToUninit sretPtr 24 =
          (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8) :=
        AtomSep.ptsToUninit_add (m := 16) (n := 8) (by decide)
      refine reaches_inspect_regs fun rbEof hrbEof => ?_
      refine reaches_bupd_focus (postTarget := ctx ∗ regsOwn rbEof ∗ StackBelow spF stackRem ∗
        ptsToUninit spF 4096 ∗ ptsToUninit chunkPtr 4096 ∗ ptsToUninit (rb.sp - 128#64) 32 ∗
        readSavedFrame rb ∗ ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8 ∗
        RustVecU8Buf m.Block cap ptr content ∗
        fdOwn (BitVec.ofNat 64 fd) .full (rdDesc pathBytes cloexec (content.length + chunk.length)) ∗
        fsEntries dqFs entries ∗ ptsTo pathPtr dqPath pathBytes ∗ m.Heap physCur slotsCur)
        hfold_chunk (by sep_cancel; try exact Entails.rfl)
        (by rw [hout32_merge, hsret_split, hcont_eq]; sep_cancel) ?_
      have hrbEof_eq : rbEof = { rbEof with
            sp := spF, x19 := BitVec.ofNat 64 fd, x20 := ptr, x21 := BitVec.ofNat 64 cap,
            x24 := sretPtr, x28 := BitVec.ofNat 64 content.length } := by rw [hcont_eq, hrbEof]
      rw [show regsOwn rbEof = regsOwn _ from congrArg regsOwn hrbEof_eq]; clear hrbEof_eq
      sym_steps 3; rw [ptsTo_leBytes64_pair]; refine reaches_inspect_regs fun rbToCl hrbToCl => ?_
      refine Reaches.mono_pre (P' := ctx ∗ regsOwn rbToCl ∗ StackBelow spF stackRem ∗
        ptsToUninit spF 4096 ∗ ptsToUninit chunkPtr 4096 ∗ ptsToUninit (rb.sp - 128#64) 32 ∗
        readSavedFrame rb ∗ fdOwn (BitVec.ofNat 64 fd) .full
          (rdDesc pathBytes cloexec (content.length + chunk.length)) ∗
        fsEntries dqFs entries ∗ ptsTo pathPtr dqPath pathBytes ∗
        (ptsToU64 sretPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (sretPtr + 8#64) .full ptr ∗
          ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 content.length) ∗
          RustVecU8Buf m.Block cap ptr content ∗ m.Heap physCur slotsCur))
        (by dsimp only [ptsToU64]; sep_cancel) ?_
      exact read_file_close_ret m sretPtr pathPtr dqFs dqPath entries pathBytes content fd
        physAvail slotsAvail _ cloexec _ rb rbToCl hpl hctx hsp_align hsp_bound hfd_ge hfd_lt
        (by rw [hrbToCl]) (by rw [hrbToCl]) (by rw [hrbToCl, hrbEof]; exact hcs_r) (by
          dsimp only [readFileExistingSpec]; simp only [hcont_le, ↓reduceIte]; sep_cancel
          refine Entails.trans ?_ (AtomSep.sepExists_intro _ cap); refine Entails.trans ?_ (AtomSep.sepExists_intro _ ptr)
          refine Entails.trans ?_ (AtomSep.sepExists_intro _ physCur); refine Entails.trans ?_ (AtomSep.sepExists_intro _ slotsCur)
          exact AtomSep.pure_sepConj_intro_left ⟨hcap_max, by omega, by omega⟩ (by sep_perm))
    · have hchunk_pos : 1 ≤ chunk.length := Nat.pos_of_ne_zero fun h0 => by rw [hx0_r, h0] at hbr_eof; simp at hbr_eof
      sym_branch hbr_tbz
      · have hrb1_sp : rb_ret.sp = spF := hcs.sp_eq; have hrb1_x19 := hcs.x19_eq
        have hrb1_x20 : rb_ret.x20 = ptr := hcs.x20_eq; have hrb1_x21 := hcs.x21_eq
        have hrb1_x23 : rb_ret.x23 = BitVec.ofNat 64 want := hcs.x23_eq
        have hrb1_x24 : rb_ret.x24 = sretPtr := hcs.x24_eq; have hrb1_x25 := hcs.x25_eq
        have hrb1_x26 := hcs.x26_eq; have hrb1_x28 := hcs.x28_eq; have hrb1_x29 := hcs.x29_eq
        refine reaches_inspect_regs fun rbChk hrbChk => ?_
        have hchk_eq : rbChk = { rbChk with
            sp := spF, x0 := BitVec.ofNat 64 chunk.length, x19 := BitVec.ofNat 64 fd, x20 := ptr,
            x21 := BitVec.ofNat 64 cap, x23 := BitVec.ofNat 64 want, x24 := sretPtr,
            x25 := 4096#64, x26 := BitVec.ofNat 64 FILE_CAP, x28 := BitVec.ofNat 64 acc.length,
            x29 := rb.sp - 96#64 } := by
          rw [hrbChk]; dsimp only; cases rb_ret
          dsimp only at hx0_r hrb1_sp hrb1_x19 hrb1_x20 hrb1_x21 hrb1_x23
          dsimp only at hrb1_x24 hrb1_x25 hrb1_x26 hrb1_x28 hrb1_x29
          subst hx0_r hrb1_sp hrb1_x19 hrb1_x20 hrb1_x21 hrb1_x23 hrb1_x24 hrb1_x25 hrb1_x26 hrb1_x28 hrb1_x29; rfl
        rw [show regsOwn rbChk = regsOwn _ from congrArg regsOwn hchk_eq]; clear hchk_eq
        sym_steps 1; sym_branch hbr_hi_want
        · exfalso; simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hwant64, Nat.mod_eq_of_lt hchunk64] at hbr_hi_want; omega
        · sym_steps 2
          simp only [bv_sub_of_le64 (by omega : FILE_CAP < 2 ^ 64) (Nat.le_trans hacc_cap hcap_max)]
          sym_branch hbr_over_cap
          · simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : FILE_CAP - acc.length < 2 ^ 64),
              Nat.mod_eq_of_lt hchunk64] at hbr_over_cap
            have hchunk_le_rem : chunk.length ≤ rem.length := by dsimp only [chunk]; rw [List.length_take]; exact Nat.min_le_right _ _
            have hcont_gt : ¬ (content.length ≤ FILE_CAP) := by rw [hcontent, List.length_append]; omega
            have hsret_split8 : ptsToUninit sretPtr 24 =
                (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 16) :=
              AtomSep.ptsToUninit_add (m := 8) (n := 16) (by decide)
            refine reaches_inspect_regs fun rbErr hrbErr => ?_
            refine reaches_bupd_focus (postTarget := ctx ∗ regsOwn rbErr ∗ StackBelow spF stackRem ∗
              ptsToUninit spF 4096 ∗ ptsToUninit chunkPtr 4096 ∗ ptsToUninit (rb.sp - 128#64) 32 ∗
              readSavedFrame rb ∗ ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 16 ∗
              RustVecU8Buf m.Block cap ptr acc ∗ fdOwn (BitVec.ofNat 64 fd) .full
                (rdDesc pathBytes cloexec (acc.length + chunk.length)) ∗
              fsEntries dqFs entries ∗ ptsTo pathPtr dqPath pathBytes ∗ m.Heap physCur slotsCur)
              hfold_chunk (by sep_cancel; try exact Entails.rfl)
              (by rw [hout32_merge, hsret_split8]; sep_cancel) ?_
            rw [hrbErr]; sym_steps 3; sym_branch hbr_cap0
            · simp only [beq_iff_eq] at hbr_cap0
              have hcap_z : cap = 0 := by
                have hz := congrArg BitVec.toNat hbr_cap0
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at hz; exact hz
              subst hcap_z
              refine reaches_extract_pure (by sep_cancel; try exact Entails.rfl)
                (rustVecU8Buf_zero_pure m.Block ptr acc) fun _ => ?_
              refine reaches_inspect_regs fun rbToCl hrbToCl => ?_
              refine Reaches.mono_pre (P' := ctx ∗ regsOwn rbToCl ∗ StackBelow spF stackRem ∗
                ptsToUninit spF 4096 ∗ ptsToUninit chunkPtr 4096 ∗ ptsToUninit (rb.sp - 128#64) 32 ∗
                readSavedFrame rb ∗ fdOwn (BitVec.ofNat 64 fd) .full
                  (rdDesc pathBytes cloexec (acc.length + chunk.length)) ∗
                fsEntries dqFs entries ∗ ptsTo pathPtr dqPath pathBytes ∗
                (ptsToU64 sretPtr .full (-1#64) ∗ ptsToUninit (sretPtr + 8#64) 16 ∗
                  m.Heap physCur slotsCur)) (by dsimp only [ptsToU64]; sep_cancel) ?_
              exact read_file_close_ret m sretPtr pathPtr dqFs dqPath entries pathBytes content fd
                physAvail slotsAvail _ cloexec _ rb rbToCl hpl hctx hsp_align hsp_bound hfd_ge hfd_lt
                (by rw [hrbToCl]) (by rw [hrbToCl]) (by rw [hrbToCl, hrbChk]; exact hcs_r) (by
                  dsimp only [readFileExistingSpec]; simp only [hcont_gt, ↓reduceIte]; sep_cancel
                  refine Entails.trans ?_ (AtomSep.sepExists_intro _ physCur)
                  refine Entails.trans ?_ (AtomSep.sepExists_intro _ slotsCur)
                  exact AtomSep.pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_perm))
            · have hcap_nz : cap ≠ 0 := by rintro rfl; simp at hbr_cap0
              refine reaches_dealloc_vec_buf hcap_nz (by sep_cancel; try exact Entails.rfl) fun hptr_nz => ?_
              rw [← AtomSep.sepConj_assoc (P := ptsToUninit ptr cap ∗ m.Block ptr cap)]
              refine reaches_inspect_regs
                (ctx := (ptsToUninit ptr cap ∗ m.Block ptr cap) ∗ ctx) fun rbD hrbD => ?_
              refine Reaches.mono_pre (P' := ctx ∗ regsOwn rbD ∗ StackBelow spF stackRem ∗
                ptsToUninit spF 4096 ∗ ptsToUninit chunkPtr 4096 ∗ ptsToUninit (rb.sp - 128#64) 32 ∗
                readSavedFrame rb ∗ ptsTo sretPtr .full (leBytes64 (-1#64)) ∗
                ptsToUninit (sretPtr + 8#64) 16 ∗ ptsToUninit ptr cap ∗ m.Block ptr cap ∗
                fdOwn (BitVec.ofNat 64 fd) .full (rdDesc pathBytes cloexec (acc.length + chunk.length)) ∗
                fsEntries dqFs entries ∗ ptsTo pathPtr dqPath pathBytes ∗ m.Heap physCur slotsCur)
                (by sep_cancel) ?_
              rw [hrbD]; sym_steps 3
              have hstack_free : m.freeStackNeed ≤ stackRem := by dsimp only [stackRem]; omega
              sym_call (rust_dealloc_block_in_runtime_ctx (onExit := onExit)
                m ptr cap physCur slotsCur hpl.runtime hrt hm)
              have hcs_dl : SimdUntouchedCs rb rb_ret :=
                simdUntouchedCs_trans hcs (by rw [hrbChk]; exact hcs_r)
              refine reaches_inspect_regs fun rbToCl hrbToCl => ?_
              refine Reaches.mono_pre (P' := ctx ∗ regsOwn rbToCl ∗ StackBelow spF stackRem ∗
                ptsToUninit spF 4096 ∗ ptsToUninit chunkPtr 4096 ∗ ptsToUninit (rb.sp - 128#64) 32 ∗
                readSavedFrame rb ∗ fdOwn (BitVec.ofNat 64 fd) .full
                  (rdDesc pathBytes cloexec (acc.length + chunk.length)) ∗
                fsEntries dqFs entries ∗ ptsTo pathPtr dqPath pathBytes ∗
                (ptsToU64 sretPtr .full (-1#64) ∗ ptsToUninit (sretPtr + 8#64) 16 ∗
                  m.Heap (physCur + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap) slotsCur))
                (by dsimp only [ptsToU64]; sep_cancel) ?_
              exact read_file_close_ret m sretPtr pathPtr dqFs dqPath entries pathBytes content fd
                physAvail slotsAvail _ cloexec _ rb rbToCl hpl hctx hsp_align hsp_bound hfd_ge hfd_lt
                (by rw [hrbToCl]) (by rw [hrbToCl])
                (by unfold SimdUntouchedCs; rw [hrbToCl]; exact hcs_dl) (by
                  dsimp only [readFileExistingSpec]; simp only [hcont_gt, ↓reduceIte]; sep_cancel
                  refine Entails.trans ?_ (AtomSep.sepExists_intro _
                    (physCur + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap))
                  refine Entails.trans ?_ (AtomSep.sepExists_intro _ slotsCur)
                  exact AtomSep.pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_perm))
          · simp only [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : FILE_CAP - acc.length < 2 ^ 64),
              Nat.mod_eq_of_lt hchunk64] at hbr_over_cap
            let needed := acc.length + chunk.length
            have hneed_le : needed ≤ FILE_CAP := by dsimp only [needed]; omega
            have hneed_pos : 1 ≤ needed := by dsimp only [needed]; omega
            have hneed64 : needed < 2 ^ 64 := by omega
            have hjoin : ∀ (newCap physNext slotsNext : Nat) (newPtr : BitVec 64)
                (rbM : MachineRegs), needed ≤ newCap → newCap ≤ FILE_CAP → 4096 ≤ newCap →
                physAvail - IO_CALL_PHYS + remGrowPhys FILE_CAP newCap ≤ physNext →
                slotsAvail - IO_CALL_SLOTS + remGrowSteps FILE_CAP newCap * IO_STEP_SLOTS ≤ slotsNext →
                rbM.sp = spF → rbM.x19 = BitVec.ofNat 64 fd → rbM.x20 = newPtr →
                rbM.x22 = BitVec.ofNat 64 newCap → rbM.x23 = BitVec.ofNat 64 chunk.length →
                rbM.x24 = sretPtr → rbM.x25 = 4096#64 → rbM.x26 = BitVec.ofNat 64 FILE_CAP →
                rbM.x27 = BitVec.ofNat 64 needed → rbM.x28 = BitVec.ofNat 64 acc.length →
                rbM.x29 = rb.sp - 96#64 → SimdUntouchedCs rb rbM →
                Reaches onExit (pl.atomAddr ioReadFileAtom.id + 348#64)
                  (ctx ∗ regsOwn rbM ∗ StackBelow spF stackRem ∗ ptsToUninit spF 4096 ∗ ptsTo chunkPtr .full chunk ∗
                    ptsToUninit (chunkPtr + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
                    ptsToUninit (chunkPtr + BitVec.ofNat 64 want) (4096 - want) ∗
                    ptsToUninit (rb.sp - 128#64) 24 ∗ ptsToUninit (rb.sp - 104#64) 8 ∗ readSavedFrame rb ∗
                    ptsToUninit sretPtr 24 ∗ RustVecU8Buf m.Block newCap newPtr acc ∗
                    fdOwn (BitVec.ofNat 64 fd) .full (rdDesc pathBytes cloexec (acc.length + chunk.length)) ∗
                    fsEntries dqFs entries ∗ ptsTo pathPtr dqPath pathBytes ∗ m.Heap physNext slotsNext) postGoal := by
              intro newCap physNext slotsNext newPtr rbM hneed_nc hnc_max hnc_4096
                hphysN hslotsN hspM hx19M hx20M hx22M hx23M hx24M hx25M hx26M hx27M hx28M hx29M hcsM
              have hnc_nz : newCap ≠ 0 := by omega
              refine reaches_open_vec_buf hnc_nz (by sep_cancel; try exact Entails.rfl)
                fun _ hnc63 hnp_nz hnp_al hnp_va hnp_bnd => ?_
              have hchunk_toNat : (BitVec.ofNat 64 chunk.length).toNat = chunk.length := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hchunk64]
              have hdst_split : ptsToUninit (newPtr + BitVec.ofNat 64 acc.length) (newCap - acc.length) =
                  (ptsToUninit (newPtr + BitVec.ofNat 64 acc.length) (BitVec.ofNat 64 chunk.length).toNat ∗
                   ptsToUninit (newPtr + BitVec.ofNat 64 needed) (newCap - needed)) := by
                rw [hchunk_toNat]
                conv => lhs; rw [show newCap - acc.length = chunk.length + (newCap - needed) from by
                  dsimp only [needed]; omega]
                rw [AtomSep.ptsToUninit_add (by omega), BitVec.add_assoc, bv_add_nat64 hneed64]
              refine Reaches.mono_pre (P' := ctx ∗ regsOwn rbM ∗ StackBelow spF stackRem ∗
                ptsToUninit spF 4096 ∗ ptsTo chunkPtr .full chunk ∗
                ptsToUninit (chunkPtr + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
                ptsToUninit (chunkPtr + BitVec.ofNat 64 want) (4096 - want) ∗
                ptsToUninit (rb.sp - 128#64) 24 ∗ ptsToUninit (rb.sp - 104#64) 8 ∗
                readSavedFrame rb ∗ ptsToUninit sretPtr 24 ∗ ptsTo newPtr .full acc ∗
                ptsToUninit (newPtr + BitVec.ofNat 64 acc.length) (BitVec.ofNat 64 chunk.length).toNat ∗
                ptsToUninit (newPtr + BitVec.ofNat 64 needed) (newCap - needed) ∗ m.Block newPtr newCap ∗
                fdOwn (BitVec.ofNat 64 fd) .full (rdDesc pathBytes cloexec (acc.length + chunk.length)) ∗
                fsEntries dqFs entries ∗ ptsTo pathPtr dqPath pathBytes ∗ m.Heap physNext slotsNext)
                (by rw [hdst_split]; sep_cancel) ?_
              have hrbM_eq : rbM = { rbM with
                  sp := spF, x19 := BitVec.ofNat 64 fd, x20 := newPtr,
                  x22 := BitVec.ofNat 64 newCap, x23 := BitVec.ofNat 64 chunk.length, x24 := sretPtr,
                  x25 := 4096#64, x26 := BitVec.ofNat 64 FILE_CAP, x27 := BitVec.ofNat 64 needed,
                  x28 := BitVec.ofNat 64 acc.length, x29 := rb.sp - 96#64 } := by
                cases rbM
                dsimp only at hspM hx19M hx20M hx22M hx23M hx24M
                dsimp only at hx25M hx26M hx27M hx28M hx29M
                subst hspM hx19M hx20M hx22M hx23M hx24M hx25M hx26M hx27M hx28M hx29M; rfl
              rw [show regsOwn rbM = regsOwn _ from congrArg regsOwn hrbM_eq]; clear hrbM_eq
              sym_steps 3
              have _hp_mc1 : chunk.length = (BitVec.ofNat 64 chunk.length).toNat := hchunk_toNat.symm
              have _hp_mc2 : (newPtr + BitVec.ofNat 64 acc.length).toNat +
                  (BitVec.ofNat 64 chunk.length).toNat ≤ 2 ^ 64 := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : acc.length < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega), hchunk_toNat]
                dsimp only [needed] at hneed_nc; omega
              have _hp_mc3 : chunkPtr.toNat + (BitVec.ofNat 64 chunk.length).toNat ≤ 2 ^ 64 := by
                rw [hchunk_toNat]; omega
              sym_call (AbiCallOk.mono_ctx hmemcpy_ctx
                (memcpy_uninit_sym_ok .full chunk hpl.runtime.sym_memcpy))
              have hcs_mc : SimdUntouchedCs rb rb_ret := simdUntouchedCs_trans hcs hcsM
              have hlen_app : (acc ++ chunk).length = needed := List.length_append
              have happ_vec := rustVecU8Buf_append_intro m.Block (acc := acc) (chunk := chunk)
                hnc_nz hneed_nc hnc63 hnp_nz hnp_al hnp_va hnp_bnd
              refine reaches_inspect_regs fun rbPostMc hrbPostMc => ?_
              refine reaches_bupd_focus (postTarget := ctx ∗ regsOwn rbPostMc ∗
                StackBelow spF stackRem ∗ ptsToUninit spF 4096 ∗ ptsToUninit chunkPtr 4096 ∗
                ptsToUninit (rb.sp - 128#64) 24 ∗ ptsToUninit (rb.sp - 104#64) 8 ∗
                readSavedFrame rb ∗ ptsToUninit sretPtr 24 ∗
                RustVecU8Buf m.Block newCap newPtr (acc ++ chunk) ∗
                fdOwn (BitVec.ofNat 64 fd) .full (rdDesc pathBytes cloexec (acc ++ chunk).length) ∗
                fsEntries dqFs entries ∗ ptsTo pathPtr dqPath pathBytes ∗ m.Heap physNext slotsNext)
                hfold_chunk (by sep_cancel; try exact Entails.rfl) (by
                  refine Entails.trans (Q := (ptsTo newPtr .full acc ∗
                      ptsTo (newPtr + BitVec.ofNat 64 acc.length) .full chunk ∗
                      ptsToUninit (newPtr + BitVec.ofNat 64 (acc.length + chunk.length))
                        (newCap - (acc.length + chunk.length)) ∗ m.Block newPtr newCap) ∗
                    (ctx ∗ regsOwn rbPostMc ∗ StackBelow spF stackRem ∗ ptsToUninit spF 4096 ∗
                      ptsToUninit chunkPtr 4096 ∗ ptsToUninit (rb.sp - 128#64) 24 ∗
                      ptsToUninit (rb.sp - 104#64) 8 ∗ readSavedFrame rb ∗ ptsToUninit sretPtr 24 ∗
                      fdOwn (BitVec.ofNat 64 fd) .full (rdDesc pathBytes cloexec (acc ++ chunk).length) ∗
                      fsEntries dqFs entries ∗ ptsTo pathPtr dqPath pathBytes ∗ m.Heap physNext slotsNext))
                    (by rw [List.length_append]; dsimp only [needed, rdDesc]; sep_cancel)
                    (Entails.trans (AtomSep.sepConj_mono happ_vec Entails.rfl) (by sep_perm))) ?_
              have hpm_eq : rbPostMc = { rbPostMc with
                  sp := spF, x19 := BitVec.ofNat 64 fd, x20 := newPtr,
                  x22 := BitVec.ofNat 64 newCap, x24 := sretPtr, x25 := 4096#64,
                  x26 := BitVec.ofNat 64 FILE_CAP, x27 := BitVec.ofNat 64 needed,
                  x29 := rb.sp - 96#64 } := by rw [hrbPostMc]
              rw [show regsOwn rbPostMc = regsOwn _ from congrArg regsOwn hpm_eq]; clear hpm_eq
              sym_steps 8
              have hmovk_fc1 : BitVec.zeroExtend 64 (BitVec.truncate 32
                  (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) &&&
                    18446744069414649855#64 ||| 2097152#64)) =
                  BitVec.ofNat 64 (FILE_CAP + 1) := by decide
              simp only [hmovk_fc1, bv_sub_of_le64 (a := FILE_CAP + 1) (b := needed) (by omega) (by omega)]
              sym_branch hbr_back
              · have hmin_next :
                    (if decide (BitVec.ofNat 64 (FILE_CAP + 1 - needed) < 4096#64) = true
                     then BitVec.ofNat 64 (FILE_CAP + 1 - needed) else 4096#64) =
                    BitVec.ofNat 64 (min (FILE_CAP + 1 - (acc ++ chunk).length) 4096) := by
                  rw [hlen_app, show (4096#64 : BitVec 64) = BitVec.ofNat 64 4096 from rfl]
                  simp only [decide_eq_true_eq]; exact bv_min_if64 (by omega) (by decide)
                have hcont' : content = (acc ++ chunk) ++ rem.drop want := by
                  rw [List.append_assoc, show chunk = rem.take want from rfl,
                      List.take_append_drop, hcontent]
                refine reaches_inspect_regs fun rbNext hrbNext =>
                  ih (acc ++ chunk) (rem.drop want) newCap physNext slotsNext newPtr rbNext
                    (by rw [hlen_app]; dsimp only [needed]; omega) hcont'
                    (by rw [hlen_app]; exact hneed_nc) hnc_max (.inr hnc_4096) hphysN hslotsN
                    (by rw [hrbNext]) (by rw [hrbNext]) (by rw [hrbNext]) (by rw [hrbNext])
                    (by rw [hrbNext]; dsimp only; exact hmin_next)
                    (by rw [hrbNext]) (by rw [hrbNext]) (by rw [hrbNext])
                    (by rw [hrbNext]; dsimp only; rw [hlen_app]) (by rw [hrbNext])
                    (by rw [hrbNext, hrbPostMc]; exact hcs_mc)
              · exfalso
                simp only [decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt hneed64] at hbr_back
                change ¬ needed ≤ 2097152 at hbr_back; omega
            sym_steps 2
            simp only [show BitVec.ofNat 64 chunk.length + BitVec.ofNat 64 acc.length =
                BitVec.ofNat 64 needed from by rw [bv_add_nat64 (by omega), Nat.add_comm]]
            sym_branch hbr_fits
            · simp only [decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hneed64, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at hbr_fits
              have hcap_4096 : 4096 ≤ cap := by rcases hcap_ge with rfl | h <;> omega
              sym_steps 2; refine reaches_inspect_regs fun rbFits hrbFits => ?_
              have hfits := hjoin cap physCur slotsCur ptr rbFits hbr_fits hcap_max hcap_4096
                hphys hslots (by rw [hrbFits]) (by rw [hrbFits]) (by rw [hrbFits]) (by rw [hrbFits])
                (by rw [hrbFits]) (by rw [hrbFits]) (by rw [hrbFits]) (by rw [hrbFits])
                (by rw [hrbFits]) (by rw [hrbFits]) (by rw [hrbFits])
                (by rw [hrbFits, hrbChk]; exact hcs_r)
              refine Reaches.mono_pre ?_ hfits; sep_cancel
            · simp only [decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hneed64, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at hbr_fits
              have hcap_lt : cap < needed := by omega
              sym_steps 2; let initCur := if cap = 0 then 4096 else cap
              have hinit_bv : (if (BitVec.ofNat 64 cap == 0#64) = true then (4096#64 : BitVec 64)
                  else BitVec.ofNat 64 cap) = BitVec.ofNat 64 initCur := by
                by_cases hc0 : cap = 0
                · subst hc0; rfl
                · have hne : (BitVec.ofNat 64 cap == 0#64) = false := by
                    rw [beq_eq_false_iff_ne]; intro heq; have hz := congrArg BitVec.toNat heq
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at hz
                    change cap = 0 at hz; exact hc0 hz
                  simp [hc0, hne, initCur]
              refine reaches_inspect_regs fun rbD0 hrbD0 => ?_
              refine read_file_dbl_loop hcode cap needed spF hspF_al hcap_lt hneed_le
                (needed - initCur) initCur rbD0 (by omega)
                (by dsimp only [initCur]; split <;> omega) (by dsimp only [initCur]; split <;> omega)
                (by dsimp only [initCur]; by_cases hc0 : cap = 0 <;> simp [hc0])
                (by rw [hrbD0]) (by rw [hrbD0]; dsimp only; exact hinit_bv) (by rw [hrbD0]) ?_
              intro finalCur rbDOut hfc_ge hfc_4096 hfc_hi hfc_dbl hspO hx9O
                h19O h20O h21O h23O h24O h25O h26O h27O h28O h29O h0O hsimdO
              rw [hrbD0] at h19O h20O h21O h23O h24O h25O h26O h27O h28O h29O h0O hsimdO
              dsimp only at h19O h20O h21O h23O h24O h25O h26O h27O h28O h29O h0O hsimdO
              have hcsO : SimdUntouchedCs rb rbDOut := by
                unfold SimdUntouchedCs; rw [hsimdO, hrbChk]; exact hcs_r
              let newCap := min finalCur FILE_CAP
              have hnc_need : needed ≤ newCap := Nat.le_min.mpr ⟨hfc_ge, hneed_le⟩
              have hnc_lt : cap < newCap := Nat.lt_of_lt_of_le hcap_lt hnc_need
              have hnc_max : newCap ≤ FILE_CAP := Nat.min_le_right _ _
              have hnc_4096 : 4096 ≤ newCap := Nat.le_min.mpr ⟨hfc_4096, by omega⟩
              have hnc_dbl : 2 * cap ≤ newCap ∨ newCap = FILE_CAP := by
                by_cases hlt_fc : finalCur < FILE_CAP
                · exact .inl (by dsimp only [newCap]; rw [Nat.min_eq_left (Nat.le_of_lt hlt_fc)]; exact hfc_dbl)
                · exact .inr (by dsimp only [newCap]; exact Nat.min_eq_right (Nat.le_of_not_lt hlt_fc))
              have hstep := remGrowSteps_step (Nat.le_refl FILE_CAP) hnc_lt hnc_max hnc_4096 hnc_dbl
              have hstep_p := remGrowPhys_step (Nat.le_refl FILE_CAP) hnc_lt hnc_max hnc_4096 hnc_dbl
              have hrp_eq : VerifiedLibraries.Mallocng.Pure.reallocPhysCost newCap =
                  VerifiedLibraries.Mallocng.Pure.mallocPhysCost newCap := rfl
              have hstep_s : remGrowSteps FILE_CAP newCap * IO_STEP_SLOTS + IO_STEP_SLOTS ≤
                  remGrowSteps FILE_CAP cap * IO_STEP_SLOTS := by
                simpa [Nat.add_mul] using Nat.mul_le_mul_right IO_STEP_SLOTS hstep
              have hms_le := mallocSlotsCost_le_io_step newCap; have hrs_le := reallocSlotsCost_le_io_step newCap
              have hnc_mmax : newCap ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ :=
                Nat.le_trans hnc_max file_cap_le_max_malloc_req
              have hnc_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hrbO_eq : rbDOut = { rbDOut with
                  sp := spF, x0 := BitVec.ofNat 64 chunk.length, x9 := BitVec.ofNat 64 finalCur,
                  x19 := BitVec.ofNat 64 fd, x20 := ptr, x21 := BitVec.ofNat 64 cap, x23 := BitVec.ofNat 64 want,
                  x24 := sretPtr, x25 := 4096#64, x26 := BitVec.ofNat 64 FILE_CAP, x27 := BitVec.ofNat 64 needed,
                  x28 := BitVec.ofNat 64 acc.length, x29 := rb.sp - 96#64 } := by
                cases rbDOut; dsimp only at hspO h0O hx9O h19O h20O h21O h23O h24O h25O h26O h27O h28O h29O
                subst hspO h0O hx9O h19O h20O h21O h23O h24O h25O h26O h27O h28O h29O; rfl
              rw [show regsOwn rbDOut = regsOwn _ from congrArg regsOwn hrbO_eq]; clear hrbO_eq
              sym_steps 5
              have hcsel_nc : (if decide (BitVec.ofNat 64 finalCur < 2097152#64) = true
                  then BitVec.ofNat 64 finalCur else BitVec.ofNat 64 FILE_CAP) = BitVec.ofNat 64 newCap := by
                simp only [decide_eq_true_eq, show (2097152#64 : BitVec 64) = BitVec.ofNat 64 FILE_CAP from rfl]
                exact bv_min_if64 (by omega) (by omega)
              simp only [hcsel_nc, bv_sub_of_le64 (a := cap) (b := acc.length) (by omega) hacc_cap,
                bv_sub_of_le64 (a := newCap) (b := acc.length) (by omega) (by omega)]
              sym_branch hbr_grow_hi
              · sym_steps 1; sym_branch hbr_lo_len
                · exfalso; simp only [decide_eq_true_eq, BitVec.lt_def, hnc_toNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : acc.length < 2 ^ 64)] at hbr_lo_len; omega
                · sym_steps 5; simp only [hx29_sub32]
                  have hpost_fg : ∀ (newPtr : BitVec 64) (physNext slotsNext : Nat) (rbFg : MachineRegs),
                      physAvail - IO_CALL_PHYS + remGrowPhys FILE_CAP newCap ≤ physNext →
                      slotsAvail - IO_CALL_SLOTS + remGrowSteps FILE_CAP newCap * IO_STEP_SLOTS ≤ slotsNext →
                      rbFg.sp = spF → rbFg.x19 = BitVec.ofNat 64 fd → rbFg.x22 = BitVec.ofNat 64 newCap →
                      rbFg.x23 = BitVec.ofNat 64 chunk.length → rbFg.x24 = sretPtr → rbFg.x25 = 4096#64 →
                      rbFg.x26 = BitVec.ofNat 64 FILE_CAP → rbFg.x27 = BitVec.ofNat 64 needed →
                      rbFg.x28 = BitVec.ofNat 64 acc.length → rbFg.x29 = rb.sp - 96#64 → SimdUntouchedCs rb rbFg →
                      Reaches onExit (pl.atomAddr ioReadFileAtom.id + 436#64)
                        (ctx ∗ regsOwn rbFg ∗ StackBelow spF stackRem ∗ ptsToUninit spF 4096 ∗ ptsTo chunkPtr .full chunk ∗
                          ptsToUninit (chunkPtr + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
                          ptsToUninit (chunkPtr + BitVec.ofNat 64 want) (4096 - want) ∗
                          ptsToU64 (rb.sp - 128#64) .full 0#64 ∗ ptsToU64 ((rb.sp - 128#64) + 8#64) .full newPtr ∗
                          ptsToU64 ((rb.sp - 128#64) + 16#64) .full (BitVec.ofNat 64 newCap) ∗
                          ptsToUninit (rb.sp - 104#64) 8 ∗ readSavedFrame rb ∗ ptsToUninit sretPtr 24 ∗
                          RustVecU8Buf m.Block newCap newPtr acc ∗
                          fdOwn (BitVec.ofNat 64 fd) .full (rdDesc pathBytes cloexec (acc.length + chunk.length)) ∗
                          fsEntries dqFs entries ∗ ptsTo pathPtr dqPath pathBytes ∗ m.Heap physNext slotsNext) postGoal := by
                    intro newPtr physNext slotsNext rbFg hphysN hslotsN hspFg h19Fg h22Fg h23Fg h24Fg h25Fg h26Fg h27Fg h28Fg h29Fg hcsFg
                    have hfg_eq : rbFg = { rbFg with
                        sp := spF, x19 := BitVec.ofNat 64 fd, x22 := BitVec.ofNat 64 newCap,
                        x23 := BitVec.ofNat 64 chunk.length, x24 := sretPtr, x25 := 4096#64,
                        x26 := BitVec.ofNat 64 FILE_CAP, x27 := BitVec.ofNat 64 needed,
                        x28 := BitVec.ofNat 64 acc.length, x29 := rb.sp - 96#64 } := by
                      cases rbFg; dsimp only at hspFg h19Fg h22Fg h23Fg h24Fg h25Fg h26Fg h27Fg h28Fg h29Fg
                      subst hspFg h19Fg h22Fg h23Fg h24Fg h25Fg h26Fg h27Fg h28Fg h29Fg; rfl
                    rw [show regsOwn rbFg = regsOwn _ from congrArg regsOwn hfg_eq]; clear hfg_eq
                    have hx29_m32 : (rb.sp - 96#64) + (-32#64) = rb.sp - 128#64 := by simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
                    have hx29_m24 : (rb.sp - 96#64) + (-24#64) = (rb.sp - 128#64) + 8#64 := by simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
                    dsimp only [ptsToU64]; sym_steps 2; sym_branch _hbr_fg_err; sym_steps 2
                    refine reaches_inspect_regs fun rbAfterFg hrbAfterFg => ?_
                    refine reaches_bupd_focus (postTarget := ctx ∗ regsOwn rbAfterFg ∗
                      StackBelow spF stackRem ∗ ptsToUninit spF 4096 ∗ ptsTo chunkPtr .full chunk ∗
                      ptsToUninit (chunkPtr + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
                      ptsToUninit (chunkPtr + BitVec.ofNat 64 want) (4096 - want) ∗
                      ptsToUninit (rb.sp - 128#64) 24 ∗ ptsToUninit (rb.sp - 104#64) 8 ∗ readSavedFrame rb ∗
                      ptsToUninit sretPtr 24 ∗ RustVecU8Buf m.Block newCap newPtr acc ∗
                      fdOwn (BitVec.ofNat 64 fd) .full (rdDesc pathBytes cloexec (acc.length + chunk.length)) ∗
                      fsEntries dqFs entries ∗ ptsTo pathPtr dqPath pathBytes ∗ m.Heap physNext slotsNext)
                      (out24_to_uninit (rb.sp - 128#64) 0#64 newPtr (BitVec.ofNat 64 newCap))
                      (by dsimp only [ptsToU64]; sep_cancel; try exact Entails.rfl) (by sep_cancel) ?_
                    exact hjoin newCap physNext slotsNext newPtr rbAfterFg hnc_need hnc_max hnc_4096 hphysN hslotsN
                      (by rw [hrbAfterFg]) (by rw [hrbAfterFg]) (by rw [hrbAfterFg]) (by rw [hrbAfterFg])
                      (by rw [hrbAfterFg]) (by rw [hrbAfterFg]) (by rw [hrbAfterFg]) (by rw [hrbAfterFg])
                      (by rw [hrbAfterFg]) (by rw [hrbAfterFg]) (by rw [hrbAfterFg]) (by rw [hrbAfterFg]; exact hcsFg)
                  have hnc_nz : newCap ≠ 0 := by omega
                  have hnc63 : newCap < 2 ^ 63 := by omega
                  by_cases hcap0 : cap = 0
                  · subst hcap0
                    refine reaches_extract_pure (by sep_cancel; try exact Entails.rfl)
                      (rustVecU8Buf_zero_pure m.Block ptr acc) fun ⟨hacc_nil, _⟩ => ?_
                    subst hacc_nil
                    have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
                    have halloc := rust_alloc_in_runtime_ctx m physCur slotsCur hpl.runtime hrt hm
                    have hfg := io_finish_grow_u8_fresh_atom_ok m (rb.sp - 128#64) physCur slotsCur m.mallocStackNeed hpl hctx hshim halloc
                    have hstack_fg : 32 + m.mallocStackNeed ≤ stackRem := by dsimp only [stackRem]; omega
                    have _hfg1 : 1 ≤ (BitVec.ofNat 64 newCap).toNat := by rw [hnc_toNat]; omega
                    have _hfg2 : (BitVec.ofNat 64 newCap).toNat ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ := by rw [hnc_toNat]; exact hnc_mmax
                    have _hfg3 : VerifiedLibraries.Mallocng.Pure.mallocPhysCost (BitVec.ofNat 64 newCap).toNat ≤ physCur := by rw [hnc_toNat]; omega
                    have _hfg4 : VerifiedLibraries.Mallocng.Pure.mallocSlotsCost (BitVec.ofNat 64 newCap).toNat ≤ slotsCur := by rw [hnc_toNat]; omega
                    sym_call hfg; sym_open_inv as ⟨newPtr⟩; simp only [hnc_toNat] at *
                    have hpack := rustVecU8Buf_fresh_intro m.Block hnc_nz hnc63 (by assumption) (by assumption) (by assumption) (by omega)
                    refine reaches_inspect_regs fun rbFg hrbFg => ?_
                    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rbFg ∗ StackBelow spF stackRem ∗
                      ptsToUninit spF 4096 ∗ ptsTo chunkPtr .full chunk ∗
                      ptsToUninit (chunkPtr + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
                      ptsToUninit (chunkPtr + BitVec.ofNat 64 want) (4096 - want) ∗
                      ptsToU64 (rb.sp - 128#64) .full 0#64 ∗ ptsToU64 ((rb.sp - 128#64) + 8#64) .full newPtr ∗
                      ptsToU64 ((rb.sp - 128#64) + 16#64) .full (BitVec.ofNat 64 newCap) ∗
                      ptsToUninit (rb.sp - 104#64) 8 ∗ readSavedFrame rb ∗ ptsToUninit sretPtr 24 ∗
                      RustVecU8Buf m.Block newCap newPtr [] ∗
                      fdOwn (BitVec.ofNat 64 fd) .full (rdDesc pathBytes cloexec (([] : List (BitVec 8)).length + chunk.length)) ∗
                      fsEntries dqFs entries ∗ ptsTo pathPtr dqPath pathBytes ∗
                      m.Heap (physCur - VerifiedLibraries.Mallocng.Pure.mallocPhysCost newCap)
                        (slotsCur - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost newCap))
                      (by sep_cancel; exact Entails.trans (by sep_perm) hpack) ?_
                    have hcs_fg : SimdUntouchedCs rb rb_ret := simdUntouchedCs_trans hcs (by unfold SimdUntouchedCs; exact hcsO)
                    exact hpost_fg newPtr _ _ rbFg (by omega) (by omega)
                      (by rw [hrbFg]) (by rw [hrbFg]) (by rw [hrbFg]) (by rw [hrbFg]) (by rw [hrbFg])
                      (by rw [hrbFg]) (by rw [hrbFg]) (by rw [hrbFg]) (by rw [hrbFg]) (by rw [hrbFg])
                      (by unfold SimdUntouchedCs; rw [hrbFg]; exact hcs_fg)
                  · refine reaches_open_vec_buf hcap0 (by sep_cancel; try exact Entails.rfl) fun _ _ hptr_nz _ _ _ => ?_
                    have hrealloc := fun oldReq => rust_realloc_in_runtime_ctx m ptr acc oldReq physCur slotsCur hpl.runtime hrt hm
                    have hfg := io_finish_grow_u8_realloc_atom_ok m (rb.sp - 128#64) ptr acc physCur slotsCur (max 64 m.reallocStackNeed) hpl hctx hrealloc
                    have hstack_fg : 32 + max 64 m.reallocStackNeed ≤ stackRem := by dsimp only [stackRem]; omega
                    have hcap_toNat : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    have hcap_bv_ne : BitVec.ofNat 64 cap ≠ 0#64 := by intro hz; have h0 := congrArg BitVec.toNat hz; rw [hcap_toNat] at h0; exact hcap0 h0
                    have _hfg2 : acc.length ≤ (BitVec.ofNat 64 cap).toNat := by rw [hcap_toNat]; exact hacc_cap
                    have _hfg3 : (BitVec.ofNat 64 cap).toNat ≤ (BitVec.ofNat 64 newCap).toNat := by rw [hcap_toNat, hnc_toNat]; exact Nat.le_of_lt hnc_lt
                    have _hfg4 : 1 ≤ (BitVec.ofNat 64 newCap).toNat := by rw [hnc_toNat]; omega
                    have _hfg5 : (BitVec.ofNat 64 newCap).toNat ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ := by rw [hnc_toNat]; exact hnc_mmax
                    have _hfg6 : VerifiedLibraries.Mallocng.Pure.reallocPhysCost (BitVec.ofNat 64 newCap).toNat ≤ physCur := by rw [hnc_toNat]; omega
                    have _hfg7 : VerifiedLibraries.Mallocng.Pure.reallocSlotsCost (BitVec.ofNat 64 newCap).toNat ≤ slotsCur := by rw [hnc_toNat]; omega
                    refine Reaches.mono_pre (P' := ctx ∗ regsOwn _ ∗ StackBelow spF stackRem ∗
                      ptsToUninit spF 4096 ∗ ptsTo chunkPtr .full chunk ∗
                      ptsToUninit (chunkPtr + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
                      ptsToUninit (chunkPtr + BitVec.ofNat 64 want) (4096 - want) ∗
                      ptsToUninit (rb.sp - 128#64) 24 ∗ ptsToUninit (rb.sp - 104#64) 8 ∗ readSavedFrame rb ∗
                      ptsToUninit sretPtr 24 ∗ ptsTo ptr .full acc ∗
                      ptsToUninit (ptr + BitVec.ofNat 64 acc.length) ((BitVec.ofNat 64 cap).toNat - acc.length) ∗
                      m.Block ptr (BitVec.ofNat 64 cap).toNat ∗
                      fdOwn (BitVec.ofNat 64 fd) .full (rdDesc pathBytes cloexec (acc.length + chunk.length)) ∗
                      fsEntries dqFs entries ∗ ptsTo pathPtr dqPath pathBytes ∗ m.Heap physCur slotsCur)
                      (by rw [hcap_toNat]; sep_cancel) ?_
                    sym_call hfg; sym_open_inv as ⟨newPtr⟩; simp only [hcap_toNat, hnc_toNat] at *
                    have hpack := rustVecU8Buf_realloc_intro m.Block (acc := acc) hnc_nz (by omega) hnc63 (by assumption) (by assumption) (by assumption) (by omega)
                    refine reaches_inspect_regs fun rbFg hrbFg => ?_
                    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rbFg ∗ StackBelow spF stackRem ∗
                      ptsToUninit spF 4096 ∗ ptsTo chunkPtr .full chunk ∗
                      ptsToUninit (chunkPtr + BitVec.ofNat 64 chunk.length) (want - chunk.length) ∗
                      ptsToUninit (chunkPtr + BitVec.ofNat 64 want) (4096 - want) ∗
                      ptsToU64 (rb.sp - 128#64) .full 0#64 ∗ ptsToU64 ((rb.sp - 128#64) + 8#64) .full newPtr ∗
                      ptsToU64 ((rb.sp - 128#64) + 16#64) .full (BitVec.ofNat 64 newCap) ∗
                      ptsToUninit (rb.sp - 104#64) 8 ∗ readSavedFrame rb ∗ ptsToUninit sretPtr 24 ∗
                      RustVecU8Buf m.Block newCap newPtr acc ∗
                      fdOwn (BitVec.ofNat 64 fd) .full (rdDesc pathBytes cloexec (acc.length + chunk.length)) ∗
                      fsEntries dqFs entries ∗ ptsTo pathPtr dqPath pathBytes ∗
                      m.Heap (physCur - VerifiedLibraries.Mallocng.Pure.reallocPhysCost newCap +
                          VerifiedLibraries.Mallocng.Pure.freePhysRefund cap)
                        (slotsCur - VerifiedLibraries.Mallocng.Pure.reallocSlotsCost newCap))
                      (by sep_cancel; exact Entails.trans (by sep_perm) hpack) ?_
                    have hcs_fg : SimdUntouchedCs rb rb_ret := simdUntouchedCs_trans hcs (by unfold SimdUntouchedCs; exact hcsO)
                    exact hpost_fg newPtr _ _ rbFg (by omega) (by omega)
                      (by rw [hrbFg]) (by rw [hrbFg]) (by rw [hrbFg]) (by rw [hrbFg]) (by rw [hrbFg])
                      (by rw [hrbFg]) (by rw [hrbFg]) (by rw [hrbFg]) (by rw [hrbFg]) (by rw [hrbFg])
                      (by unfold SimdUntouchedCs; rw [hrbFg]; exact hcs_fg)
              · exfalso
                simp only [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : cap - acc.length < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : newCap - acc.length < 2 ^ 64)] at hbr_grow_hi; omega
      · exfalso
        rw [hx0_r, BitVec.getLsbD_ofNat,
            Nat.testBit_lt_two_pow (by omega : chunk.length < 2 ^ 63)] at hbr_tbz
        exact Bool.noConfusion hbr_tbz

end LibsignalBinary.Proofs.Cli.IoReadFile
