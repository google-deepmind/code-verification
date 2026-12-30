/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
public import VerifiedLibraries.Musl.Proofs.SetThreadArea
public import VerifiedLibraries.Musl.Proofs.TsdDefs

/-!
# Musl `__init_tp` Proof (`VerifiedLibraries.Musl.Proofs.InitTp`)

Verifies `init_tpAtom` (`__init_tp(td)`):
1. Stores `td->self = td` at `[td, td + 8)` and advances `x0 := td + 0xc8`.
2. Calls `__set_thread_area(td + 0xc8)`, setting `TPIDR_EL0 := td + 0xc8` and returning `0`.
3. Sets `libc.can_do_threads := 1` at `__libc + 0x0`, sets `td->detach_state := 2` at `td + 0x28`,
   invokes `SYS_set_tid_address(&__thread_list_lock)` (`w8 = 96`), populates `td->locale`
   (`__libc + 0x38` at `td + 0x98`), `td->tid` (`SIM_TID` at `td + 0x20`), `td->robust_list.head`
   (`td + 0x78` at `td + 0x78`), `td->prev = td->next = td` (`td + 0x08`, `td + 0x10`), and
   `td->sysinfo` (`*__sysinfo` at `td + 0x18`), returning `0`.
4. Freezes `tpidrOwn .full (td + 0xc8)` to `tpidrOwn .discarded (td + 0xc8)` via `tpidrOwn_persist`
   and carves `[td + 0x24, td + 0x28)` (`= (td + 0xc8) - 0xa4`) into `ErrnoOwn`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

public section

/-- AAPCS64 contract for `__init_tp(td)`: initializes thread descriptor `td` (`200` B), sets
    `libc.can_do_threads := 1` (`__libc + 0x0`), installs `TPIDR_EL0 := td + 0xc8` frozen into
    `ErrnoOwn`, and returns `0`. -/
@[expose] def initTpSpec (pl : LinkPlacement) (oldTp : BitVec 64)
    (tdBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0.toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 ∧
      tdBs.length = Pure.pthreadPrefixBytes ∧
      libcBs.length = libcAtom.size ∧
      sysinfoBs.length = sysinfoAtom.size⌝ ∗
    ptsTo rb.x0 .full tdBs ∗
    ptsTo (pl.symAddr "__libc") .full libcBs ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
    tpidrOwn .full oldTp
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ErrnoOwn ∗
    ptsTo (pl.symAddr "__libc") .full (AtomSep.Pure.writeSlice libcBs 0 [1#8]) ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs

#derive_abi_frames initTpSpec

/-- TSD-aware AAPCS64 contract for `__init_tp(td)`: initializes thread descriptor `td` (`200` B,
    4-byte aligned with zeroed `tsd_used`, `cancelbuf`, and `tsd` slots), sets
    `libc.can_do_threads := 1` (`__libc + 0x0`), installs `TPIDR_EL0 := td + 0xc8` frozen into
    `ThreadTlsFullOwn 0#64 0#8 0#64`, and returns `0`. -/
@[expose] def initTpTsdSpec (pl : LinkPlacement) (oldTp : BitVec 64)
    (tdBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0.toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 ∧
      rb.x0.toNat % 4 = 0 ∧
      tdBs.length = Pure.pthreadPrefixBytes ∧
      AtomSep.Pure.readSlice tdBs 0x32 1 = [0#8] ∧
      AtomSep.Pure.readSlice tdBs 0x68 8 = leBytes64 0#64 ∧
      AtomSep.Pure.readSlice tdBs 0x70 8 = leBytes64 0#64 ∧
      libcBs.length = libcAtom.size ∧
      sysinfoBs.length = sysinfoAtom.size⌝ ∗
    ptsTo rb.x0 .full tdBs ∗
    ptsTo (pl.symAddr "__libc") .full libcBs ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
    tpidrOwn .full oldTp
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ThreadTlsFullOwn 0#64 0#8 0#64 ∗
    ptsTo (pl.symAddr "__libc") .full (AtomSep.Pure.writeSlice libcBs 0 [1#8]) ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs

#derive_abi_frames initTpTsdSpec

end

private theorem tp_sub_0x96_eq_td_add_0x32 (td : BitVec 64) :
    (td + 0xc8#64) - 0x96#64 = td + 0x32#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

private theorem tp_sub_0x60_eq_td_add_0x68 (td : BitVec 64) :
    (td + 0xc8#64) - 0x60#64 = td + 0x68#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

private theorem tp_sub_0x58_eq_td_add_0x70 (td : BitVec 64) :
    (td + 0xc8#64) - 0x58#64 = td + 0x70#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

private theorem split_td_for_init_tp (td : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = Pure.pthreadPrefixBytes) :
    ptsTo td .full bs ⊢ |==>
      (ptsToUninit td 36 ∗
        ptsToU32 ((td + 0xc8#64) - 0xa4#64) .full (word32OfBytesLE bs 0x24) ∗
        ptsToUninit (td + 40#64) 10 ∗
        ptsTo ((td + 0xc8#64) - 0x96#64) .full (AtomSep.Pure.readSlice bs 0x32 1) ∗
        ptsToUninit (td + 51#64) 53 ∗
        ptsToU64 ((td + 0xc8#64) - 0x60#64) .full (word64OfBytesLE bs 0x68) ∗
        ptsToU64 ((td + 0xc8#64) - 0x58#64) .full (word64OfBytesLE bs 0x70) ∗
        ptsToUninit (td + 120#64) 80) := by
  have hc8 : Pure.pthreadPrefixBytes = 200 := rfl
  rw [Pure.tp_sub_0xa4_eq_td_add_0x24, tp_sub_0x96_eq_td_add_0x32,
      tp_sub_0x60_eq_td_add_0x68, tp_sub_0x58_eq_td_add_0x70]
  dsimp only [ptsToU32, ptsToU64]
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega : 0x24 + 4 ≤ bs.length),
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega : 0x68 + 8 ≤ bs.length),
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega : 0x70 + 8 ≤ bs.length)]
  unfold AtomSep.Pure.readSlice
  sep_frame

private def initTpCoreSpec (pl : LinkPlacement) (oldTp : BitVec 64)
    (tdBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := (initTpSpec pl oldTp tdBs libcBs sysinfoDq sysinfoBs).pre
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    tpidrOwn .discarded (rb.x0 + 0xc8#64) ∗
    ptsToU32 ((rb.x0 + 0xc8#64) - 0xa4#64) .full (word32OfBytesLE tdBs 0x24) ∗
    ptsTo ((rb.x0 + 0xc8#64) - 0x96#64) .full (AtomSep.Pure.readSlice tdBs 0x32 1) ∗
    ptsToU64 ((rb.x0 + 0xc8#64) - 0x60#64) .full (word64OfBytesLE tdBs 0x68) ∗
    ptsToU64 ((rb.x0 + 0xc8#64) - 0x58#64) .full (word64OfBytesLE tdBs 0x70) ∗
    ptsTo (pl.symAddr "__libc") .full (AtomSep.Pure.writeSlice libcBs 0 [1#8]) ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs

private theorem word64OfBytesLE_zero_of_readSlice {bs : List (BitVec 8)} {off : Nat}
    (hbnd : off + 8 ≤ bs.length) (h : AtomSep.Pure.readSlice bs off 8 = leBytes64 0#64) :
    word64OfBytesLE bs off = 0#64 := by
  have hle : leBytes64 (word64OfBytesLE bs off) = leBytes64 0#64 :=
    (AtomSep.Pure.leBytes64_word64OfBytesLE hbnd).trans h
  simpa using congrArg (fun l => word64OfBytesLE l 0) hle

private theorem tp_sub_0xa4_align4 {td : BitVec 64}
    (hbnd : td.toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64) (halign : td.toNat % 4 = 0) :
    ((td + 0xc8#64) - 0xa4#64).toNat % 4 = 0 := by
  have hc8 : Pure.pthreadPrefixBytes = 200 := rfl
  have h24 : (0x24#64 : BitVec 64).toNat = 36 := rfl
  have hadd : (td + 0x24#64).toNat = td.toNat + 36 := by
    rw [BitVec.toNat_add, h24, Nat.mod_eq_of_lt (by omega)]
  rw [Pure.tp_sub_0xa4_eq_td_add_0x24, hadd]
  omega

private theorem pack_threadTlsFullOwn (td : BitVec 64) (errnoVal : BitVec 32)
    (hbnd : td.toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64) (halign : td.toNat % 4 = 0) :
    (tpidrOwn .discarded (td + 0xc8#64) ∗
      ptsToU32 ((td + 0xc8#64) - 0xa4#64) .full errnoVal ∗
      ptsTo ((td + 0xc8#64) - 0x96#64) .full [0#8] ∗
      ptsToU64 ((td + 0xc8#64) - 0x60#64) .full 0#64 ∗
      ptsToU64 ((td + 0xc8#64) - 0x58#64) .full 0#64) ⊢
      ThreadTlsFullOwn 0#64 0#8 0#64 := by
  let tp := td + 0xc8#64
  have htp_align : (tp - 0xa4#64).toNat % 4 = 0 := tp_sub_0xa4_align4 hbnd halign
  unfold ThreadTlsFullOwn ThreadTlsAt TpAlignedCtx ErrnoAt TsdTlsAt CancelBufAt
  refine Entails.trans ?_ (sepExists_intro _ tp)
  refine Entails.trans (Q :=
    (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal) ∗
    ((ptsToU64 (tp - 0x58#64) .full 0#64 ∗ ptsTo (tp - 0x96#64) .full [0#8]) ∗
      ptsToU64 (tp - 0x60#64) .full 0#64)) (by sep_perm) ?_
  refine Entails.trans (Q :=
    ((tpidrOwn .discarded tp ∗ ⌜(tp - 0xa4#64).toNat % 4 = 0⌝) ∗
      (∃ₛ ev : BitVec 32, ptsToU32 (tp - 0xa4#64) .full ev)) ∗
    ((ptsToU64 (tp - 0x58#64) .full 0#64 ∗ ptsTo (tp - 0x96#64) .full [0#8]) ∗
      ptsToU64 (tp - 0x60#64) .full 0#64)) ?_ (by sep_perm)
  refine sepConj_mono ?_ (Entails.refl _)
  refine sepConj_mono ?_ (sepExists_intro _ errnoVal)
  exact Entails.trans (pure_sepConj_intro_left htp_align (Entails.refl _)) (by sep_perm)

private theorem pack_errnoOwn (tp : BitVec 64) (errnoVal : BitVec 32) :
    (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal) ⊢ ErrnoOwn := by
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

private theorem reaches_intro_main_of_tpidr_full {onExit : ProcessOutcome → Prop}
    {pc tp : BitVec 64} {ctx R A1 A2 A3 A4 B : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ isMainThread ∗ R ∗ A1 ∗ A2 ∗ A3 ∗ A4 ∗ tpidrOwn .full tp ∗ B) post) :
    Reaches onExit pc (ctx ∗ R ∗ A1 ∗ A2 ∗ A3 ∗ A4 ∗ tpidrOwn .full tp ∗ B) post :=
  Reaches.mono_pre (P' := tpidrOwn .full tp ∗ (ctx ∗ R ∗ A1 ∗ A2 ∗ A3 ∗ A4 ∗ B)) (by sep_perm)
    (Reaches.intro_singleThread_of_tpidr_full
      (Reaches.mono_pre (Entails.trans (sepConj_elim_right _ _) (by sep_perm)) h))

private theorem init_tp_core_ok_of_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (oldTp : BitVec 64) (tdBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded init_tpAtom pl)
    (hset_tp : AbiCallOk onExit
      (pl.callTarget init_tpAtom.id 0x14 (.sym "__set_thread_area" false))
      ctx (setThreadAreaSpec oldTp)) :
    AbiCallOk onExit (pl.atomAddr init_tpAtom.id) ctx
      (initTpCoreSpec pl oldTp tdBs libcBs sysinfoDq sysinfoBs) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [initTpCoreSpec, initTpSpec]
  apply Reaches.assert_pure
    (φ := rb.x0.toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 ∧
      tdBs.length = Pure.pthreadPrefixBytes ∧
      libcBs.length = libcAtom.size ∧
      sysinfoBs.length = sysinfoAtom.size)
    (by sep_cancel)
  rintro ⟨htd_bound, htd_len, hlibc_len, hsys_len⟩
  have _ := htd_bound
  have _ := htd_len
  have hlibc_len' : libcBs.length = 104 := hlibc_len
  have hsys_len' : sysinfoBs.length = 8 := hsys_len
  sep_apply split_td_for_init_tp
  sym_stack_alloc 32
  sym_steps
  sym_call hset_tp
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_cancel)
  intro hx0
  rw [hx0]
  sym_steps
  apply reaches_intro_main_of_tpidr_full
  apply step_atom_svc_set_tid_address_noReloc (atom := init_tpAtom) (pl := pl) (off := 0x44) hcode
  · rfl
  · have hpc : (pl.atomAddr init_tpAtom.id + BitVec.ofNat 64 0x44) + 4#64 =
        pl.atomAddr init_tpAtom.id + 72#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [hpc, mk_with_x0]
    sym_steps
    sym_stack_free
    have h1_eq : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 := rfl
    rw [h1_eq]
    sep_apply (tpidrOwn_persist .full (rb.x0 + 0xc8#64))
    sym_ret

public section

/-- TSD-aware general `init_tpAtom` contract parameterized over any persistent context `ctx`,
    retaining `ThreadTlsFullOwn 0#64 0#8 0#64`. -/
theorem init_tp_tsd_ok_of_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (oldTp : BitVec 64) (tdBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded init_tpAtom pl)
    (hset_tp : AbiCallOk onExit
      (pl.callTarget init_tpAtom.id 0x14 (.sym "__set_thread_area" false))
      ctx (setThreadAreaSpec oldTp)) :
    AbiCallOk onExit (pl.atomAddr init_tpAtom.id) ctx
      (initTpTsdSpec pl oldTp tdBs libcBs sysinfoDq sysinfoBs) := by
  intro rb cap hsp hcap
  dsimp only [initTpTsdSpec]
  apply Reaches.assert_pure
    (φ := rb.x0.toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 ∧
      rb.x0.toNat % 4 = 0 ∧
      tdBs.length = Pure.pthreadPrefixBytes ∧
      AtomSep.Pure.readSlice tdBs 0x32 1 = [0#8] ∧
      AtomSep.Pure.readSlice tdBs 0x68 8 = leBytes64 0#64 ∧
      AtomSep.Pure.readSlice tdBs 0x70 8 = leBytes64 0#64 ∧
      libcBs.length = libcAtom.size ∧
      sysinfoBs.length = sysinfoAtom.size)
    (by sep_cancel)
  rintro ⟨htd_bound, htd_align, htd_len, h32, h68, h70, hlibc_len, hsys_len⟩
  have hc8 : Pure.pthreadPrefixBytes = 200 := rfl
  have hw68 : word64OfBytesLE tdBs 0x68 = 0#64 :=
    word64OfBytesLE_zero_of_readSlice (by omega) h68
  have hw70 : word64OfBytesLE tdBs 0x70 = 0#64 :=
    word64OfBytesLE_zero_of_readSlice (by omega) h70
  have hcore := init_tp_core_ok_of_ctx onExit pl ctx oldTp tdBs libcBs sysinfoDq sysinfoBs
    hcode hset_tp rb cap hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcore)
  · dsimp only [initTpCoreSpec, initTpSpec]
    refine Entails.trans ?_
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨htd_bound, htd_len, hlibc_len, hsys_len⟩ (Entails.refl _)))))
    sep_cancel
  · intro pc'
    refine sepConj_mono (Entails.refl _) (sepExists_mono fun rb' =>
      sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) ?_)))
    dsimp only [initTpCoreSpec]
    rw [h32, hw68, hw70]
    refine Entails.trans (Q :=
      (tpidrOwn .discarded (rb.x0 + 0xc8#64) ∗
        ptsToU32 ((rb.x0 + 0xc8#64) - 0xa4#64) .full (word32OfBytesLE tdBs 0x24) ∗
        ptsTo ((rb.x0 + 0xc8#64) - 0x96#64) .full [0#8] ∗
        ptsToU64 ((rb.x0 + 0xc8#64) - 0x60#64) .full 0#64 ∗
        ptsToU64 ((rb.x0 + 0xc8#64) - 0x58#64) .full 0#64) ∗
      (⌜rb'.x0 = 0#64⌝ ∗
        ptsTo (pl.symAddr "__libc") .full (AtomSep.Pure.writeSlice libcBs 0 [1#8]) ∗
        ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs)) (by sep_perm) ?_
    refine Entails.trans
      (sepConj_mono_left _ (pack_threadTlsFullOwn rb.x0 (word32OfBytesLE tdBs 0x24) htd_bound htd_align))
      (by sep_perm)

/-- Concrete TSD-aware `init_tpAtom` contract against `set_thread_areaAtom`. -/
theorem init_tp_tsd_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (oldTp : BitVec 64) (tdBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hsym_set : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id)
    (hven_set : pl.veneerAt init_tpAtom.id 0x14 = none) :
    AbiCallOk onExit (pl.atomAddr init_tpAtom.id)
      (CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl)
      (initTpTsdSpec pl oldTp tdBs libcBs sysinfoDq sysinfoBs) := by
  apply init_tp_tsd_ok_of_ctx onExit pl
    (CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl)
    oldTp tdBs libcBs sysinfoDq sysinfoBs
  · exact sepConj_elim_left _ _
  · rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_set]
    exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) (set_thread_area_sym_ok oldTp hsym_set)

@[fn_spec "__init_tp"]
theorem init_tp_tsd_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (oldTp : BitVec 64) (tdBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hsym : pl.symAddr "__init_tp" = pl.atomAddr init_tpAtom.id)
    (hsym_set : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id)
    (hven_set : pl.veneerAt init_tpAtom.id 0x14 = none) :
    AbiCallOk onExit (pl.symAddr "__init_tp")
      (CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl)
      (initTpTsdSpec pl oldTp tdBs libcBs sysinfoDq sysinfoBs) := by
  rw [hsym]
  exact init_tp_tsd_atom_ok onExit pl oldTp tdBs libcBs sysinfoDq sysinfoBs hsym_set hven_set

/-- General `init_tpAtom` contract parameterized over any persistent code/callee context `ctx`. -/
theorem init_tp_ok_of_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (oldTp : BitVec 64) (tdBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded init_tpAtom pl)
    (hset_tp : AbiCallOk onExit
      (pl.callTarget init_tpAtom.id 0x14 (.sym "__set_thread_area" false))
      ctx (setThreadAreaSpec oldTp)) :
    AbiCallOk onExit (pl.atomAddr init_tpAtom.id) ctx
      (initTpSpec pl oldTp tdBs libcBs sysinfoDq sysinfoBs) := by
  refine AbiCallOk.conseq
    (spec := initTpCoreSpec pl oldTp tdBs libcBs sysinfoDq sysinfoBs)
    (spec' := initTpSpec pl oldTp tdBs libcBs sysinfoDq sysinfoBs)
    (Nat.le_refl 32) (fun _ => Entails.refl _) (fun rb rb' => ?_)
    (init_tp_core_ok_of_ctx onExit pl ctx oldTp tdBs libcBs sysinfoDq sysinfoBs hcode hset_tp)
  dsimp only [initTpCoreSpec, initTpSpec]
  refine Entails.trans (Q :=
    (tpidrOwn .discarded (rb.x0 + 0xc8#64) ∗
      ptsToU32 ((rb.x0 + 0xc8#64) - 0xa4#64) .full (word32OfBytesLE tdBs 0x24)) ∗
    (⌜rb'.x0 = 0#64⌝ ∗
      ptsTo (pl.symAddr "__libc") .full (AtomSep.Pure.writeSlice libcBs 0 [1#8]) ∗
      ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs)) (by sep_cancel) ?_
  refine Entails.trans
    (sepConj_mono_left _ (pack_errnoOwn (rb.x0 + 0xc8#64) (word32OfBytesLE tdBs 0x24)))
    (by sep_perm)

/-- Concrete `init_tpAtom` contract against `set_thread_areaAtom`. -/
theorem init_tp_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (oldTp : BitVec 64) (tdBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hsym_set : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id)
    (hven_set : pl.veneerAt init_tpAtom.id 0x14 = none) :
    AbiCallOk onExit (pl.atomAddr init_tpAtom.id)
      (CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl)
      (initTpSpec pl oldTp tdBs libcBs sysinfoDq sysinfoBs) := by
  apply init_tp_ok_of_ctx onExit pl
    (CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl)
    oldTp tdBs libcBs sysinfoDq sysinfoBs
  · exact sepConj_elim_left _ _
  · rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_set]
    exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) (set_thread_area_sym_ok oldTp hsym_set)

@[fn_spec "__init_tp"]
theorem init_tp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (oldTp : BitVec 64) (tdBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hsym : pl.symAddr "__init_tp" = pl.atomAddr init_tpAtom.id)
    (hsym_set : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id)
    (hven_set : pl.veneerAt init_tpAtom.id 0x14 = none) :
    AbiCallOk onExit (pl.symAddr "__init_tp")
      (CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl)
      (initTpSpec pl oldTp tdBs libcBs sysinfoDq sysinfoBs) := by
  rw [hsym]
  exact init_tp_atom_ok onExit pl oldTp tdBs libcBs sysinfoDq sysinfoBs hsym_set hven_set

end

end VerifiedLibraries.Musl
