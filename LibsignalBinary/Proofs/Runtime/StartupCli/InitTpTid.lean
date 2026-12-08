/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.StartupCli.Defs

/-!
# `__init_tp` Proof Persisting `td->tid` (`StartupCli.InitTpTid`)

Verifies GCC-compiled `init_tpAtom` (`__init_tp(td)`, `stackNeed := 32`) against `initTpTidSpec`,
persisting `ptsToU32 (tp - 0xa8#64) .discarded 1#32` (`td->tid = SIM_TID` written after
`SYS_set_tid_address`) via `AtomSep.ptsTo_persist` alongside `tpidrOwn .discarded tp` and `ErrnoOwn`
for [LibsignalBinary](../../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.StartupCli.InitTpTid

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp SepPersistent Entails AbiCallOk Reaches SimdRegs MachineRegs
  ptsTo ptsToU32 ptsToUninit tpidrOwn tpidrOwn_persist ptsTo_persist bupd_mono bupd_frame_r
  bupd_sepConj sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left
  sepConj_elim_right sepExists_intro step_atom_svc_set_tid_address_noReloc)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.Pure (leBytes32_word32OfBytesLE)
open VerifiedLibraries.MuslRust (ErrnoOwn init_tpAtom set_thread_areaAtom libcAtom sysinfoAtom
  setThreadAreaSpec set_thread_area_sym_ok)
open VerifiedLibraries.MuslRust.Pure (pthreadPrefixBytes tp_sub_0xa4_eq_td_add_0x24)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (initTpTidSpec)

theorem tp_sub_0xa8_eq_td_add_0x20 (td : BitVec 64) :
    (td + 0xc8#64) - 0xa8#64 = td + 0x20#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have h : (0xc8#64 : BitVec 64) + -0xa8#64 = 0x20#64 := by decide
  rw [h]

private theorem split_td_for_init_tp_tid (td : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = pthreadPrefixBytes) :
    ptsTo td .full bs ⊢ |==>
      (ptsToUninit td 32 ∗
        ptsTo (td + 0x20#64) .full (leBytes32 (word32OfBytesLE bs 0x20)) ∗
        ptsToU32 ((td + 0xc8#64) - 0xa4#64) .full (word32OfBytesLE bs 0x24) ∗
        ptsToUninit (td + 40#64) 160) := by
  have hc8 : pthreadPrefixBytes = 200 := rfl
  rw [tp_sub_0xa4_eq_td_add_0x24]
  dsimp only [ptsToU32]
  rw [leBytes32_word32OfBytesLE (by omega : 0x20 + 4 ≤ bs.length),
      leBytes32_word32OfBytesLE (by omega : 0x24 + 4 ≤ bs.length)]
  sep_frame

private theorem freeze_tpidr_tid_and_errnoOwn (tp : BitVec 64) (errnoVal : BitVec 32) :
    (tpidrOwn .full tp ∗ ptsToU32 (tp - 0xa8#64) .full 1#32 ∗
      ptsToU32 (tp - 0xa4#64) .full errnoVal) ⊢
      |==> (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa8#64) .discarded 1#32 ∗ ErrnoOwn) := by
  have hpers :
      (tpidrOwn .full tp ∗ ptsToU32 (tp - 0xa8#64) .full 1#32) ⊢
        |==> (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa8#64) .discarded 1#32) :=
    Entails.trans
      (sepConj_mono (tpidrOwn_persist .full tp)
        (ptsTo_persist (tp - 0xa8#64) .full (leBytes32 1#32)))
      (bupd_sepConj _ _)
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm) ?_
  refine Entails.trans (sepConj_mono_left _ hpers) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  apply bupd_mono
  have hdup : tpidrOwn .discarded tp ⊢ tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp := by
    sep_cancel
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hdup)) ?_
  have hperm :
      ((tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp) ∗
        ptsToU32 (tp - 0xa8#64) .discarded 1#32) ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal ⊢
      tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa8#64) .discarded 1#32 ∗
        (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal) := by
    sep_perm
  refine Entails.trans hperm (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  unfold ErrnoOwn
  refine Entails.trans ?_
    (sepExists_intro
      (fun t => ∃ₛ ev, tpidrOwn .discarded t ∗ ptsToU32 (t - 0xa4#64) .full ev)
      tp)
  exact sepExists_intro
    (fun ev => tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full ev)
    errnoVal

private theorem mk_with_x0 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
    x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64)
    (pstate : PState) (fpsr : BitVec 32) (simd : SimdRegs) (v : BitVec 64) :
    ({ MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
        x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr simd
       with x0 := v } : MachineRegs) =
    MachineRegs.mk v x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
      x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr simd := rfl

/-- General `init_tpAtom` contract persisting `ptsToU32 (tp - 0xa8#64) .discarded 1#32`. -/
theorem init_tp_tid_ok_of_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (oldTp : BitVec 64) (tdBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded init_tpAtom pl)
    (hset_tp : AbiCallOk onExit
      (pl.callTarget init_tpAtom.id 0x18 (.sym "__set_thread_area" false))
      ctx (setThreadAreaSpec oldTp)) :
    AbiCallOk onExit (pl.atomAddr init_tpAtom.id) ctx
      (initTpTidSpec pl oldTp tdBs libcBs sysinfoDq sysinfoBs) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [initTpTidSpec]
  apply Reaches.assert_pure
    (φ := rb.x0.toNat + pthreadPrefixBytes ≤ 2 ^ 64 ∧
      tdBs.length = pthreadPrefixBytes ∧
      libcBs.length = libcAtom.size ∧
      sysinfoBs.length = sysinfoAtom.size)
    (by sep_cancel)
  rintro ⟨htd_bound, htd_len, hlibc_len, hsys_len⟩
  have _ := htd_bound
  have _ := htd_len
  have hlibc_len' : libcBs.length = 104 := hlibc_len
  have hsys_len' : sysinfoBs.length = 8 := hsys_len
  sep_apply split_td_for_init_tp_tid
  sym_stack_alloc 32
  sym_steps
  sym_call hset_tp
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_cancel)
  intro hx0
  rw [hx0]
  sym_steps
  apply step_atom_svc_set_tid_address_noReloc (atom := init_tpAtom) (pl := pl) (off := 0x48) hcode
  · rfl
  · have hpc : (pl.atomAddr init_tpAtom.id + BitVec.ofNat 64 0x48) + 4#64 =
        pl.atomAddr init_tpAtom.id + 76#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [hpc, mk_with_x0]
    sym_steps
    sym_stack_free
    have h1_eq : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 := rfl
    have htid_val :
        ptsTo (rb.x0 + 0x20#64) .full
          (leBytes32 (BitVec.truncate 32 Arm64.SIM_TID)) =
        ptsToU32 ((rb.x0 + 0xc8#64) - 0xa8#64) .full 1#32 := by
      rw [tp_sub_0xa8_eq_td_add_0x20]
      rfl
    rw [h1_eq, htid_val]
    sep_apply freeze_tpidr_tid_and_errnoOwn
    sym_ret

/-- Concrete `init_tpAtom` contract against `set_thread_areaAtom`. -/
theorem init_tp_with_tid_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (oldTp : BitVec 64) (tdBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hsym_set : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id)
    (hven_set : pl.veneerAt init_tpAtom.id 0x18 = none) :
    AbiCallOk onExit (pl.atomAddr init_tpAtom.id)
      (CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl)
      (initTpTidSpec pl oldTp tdBs libcBs sysinfoDq sysinfoBs) := by
  apply init_tp_tid_ok_of_ctx onExit pl
    (CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl)
    oldTp tdBs libcBs sysinfoDq sysinfoBs
  · exact sepConj_elim_left _ _
  · rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_set]
    exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) (set_thread_area_sym_ok oldTp hsym_set)

theorem init_tp_with_tid_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (oldTp : BitVec 64) (tdBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hsym : pl.symAddr "__init_tp" = pl.atomAddr init_tpAtom.id)
    (hsym_set : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id)
    (hven_set : pl.veneerAt init_tpAtom.id 0x18 = none) :
    AbiCallOk onExit (pl.symAddr "__init_tp")
      (CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl)
      (initTpTidSpec pl oldTp tdBs libcBs sysinfoDq sysinfoBs) := by
  rw [hsym]
  exact init_tp_with_tid_atom_ok onExit pl oldTp tdBs libcBs sysinfoDq sysinfoBs hsym_set hven_set

end LibsignalBinary.Proofs.Runtime.StartupCli.InitTpTid
