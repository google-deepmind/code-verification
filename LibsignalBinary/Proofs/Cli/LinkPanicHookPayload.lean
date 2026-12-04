/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng
-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec
-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookFmt3
import LibsignalBinary.Proofs.Runtime.AllocShims
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy

/-!
# Panic Payload Materialization (`Cli.LinkPanicHookPayload`)

Verifies `<String as fmt::Write>::write_str` (fresh `(0, 1, 0)`), `Formatter::pad` + `<&str as Display>::fmt`
into a fresh `String`, `<FormatStringPayload as PanicPayload>::get`, and
`<StaticStrPayload as PanicPayload>::get` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkPanicHookPayload

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk CodeAtomLoaded Dfrac Entails MachineRegs
  RODataAtomLoaded Reaches SepPersistent SepProp StackBelow bupd_frame_l bupd_frame_r emp
  ptsTo ptsToU64 ptsToUninit ptsTo_append ptsTo_nil ptsTo_uninit_of_full ptsToUninit_add
  pure_intro pure_sepConj_elim_left pure_sepConj_intro_left regsOwn roDataAtomLoaded_bounds
  sepConj_elim_right sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro
  sepExists_mono sepExists_sepConj_left)
open Carbon.ObjLink (LinkPlacement ObjDataAtom TargetRef relocSiteAt)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (defaultFmtFlags doReserveFreshSpec
  doReserveFreshSpec_frameX16 doReserveFreshSpec_frameX30 do_reserve_fresh_atom_ok fmtWriteStrSpec
  fmtWriteStrSpec_frameX16 fmtWriteStrSpec_frameX30 formatterBytes rawVecGrowCapGen_eq_u8
  rawVecGrowCapGen_ge_req
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom)
open VerifiedLibraries.RustStd.Pure (rawVecGrowCap)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimePlacement)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_alloc_in_runtime_ctx rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicHookChunk1 PanicHookChunk3
  PanicHookLoadedCtx PanicHookPlacement)
open LibsignalBinary.Generated.PanicHook (lanon_1699e6c0cf99637dfdb5a66151c647f0_101Atom
  lanon_1699e6c0cf99637dfdb5a66151c647f0_767Atom
  rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom
  rNvXs_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB4_19FormatStringPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom)
open LibsignalBinary.Generated.Runtime (lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom
  rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom
  rNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (PanicHookExtraCtx PanicHookExtraPlacement
  reaches_mat_uninit roDataAtomLoaded_abs64_target_slot)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1 (exec_abi_tail_jump intro_pure_in_tail_pre
  step_atom_jump_br)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt3 (fmtOneCbArgSpec fmtWriteOneCbSpec
  fmtWriteOneCbSpec_frameX16 fmtWriteOneCbSpec_frameX30 fmt_write_one_cb_sym_ok)

attribute [local simp] doReserveFreshSpec_frameX16 doReserveFreshSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 fmtWriteStrSpec_frameX16 fmtWriteStrSpec_frameX30
  fmtWriteOneCbSpec_frameX16 fmtWriteOneCbSpec_frameX30

/-! ## 1. Shared Quadword / Alignment / `.data.rel.ro` Helpers & `<String as fmt::Write>::write_str` -/

@[simp]
theorem readSlice_zero_leBytes64_pair (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl
@[simp]
theorem readSlice_zero_leBytes64_pair_append (a b : BitVec 64) (rest : List (BitVec 8)) :
    Carbon.Pure.readSlice (leBytes64 a ++ (leBytes64 b ++ rest)) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold Carbon.Pure.readSlice leBytes64; rfl
@[simp]
theorem word64_pair_0 (a b : BitVec 64) : word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp
@[simp]
theorem word64_pair_8 (a b : BitVec 64) : word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp

theorem leBytes128_concat (a b : BitVec 64) :
    leBytes128 (b ++ a) = leBytes64 a ++ leBytes64 b := by
  unfold leBytes128
  have hlo : BitVec.extractLsb' 0 64 (b ++ a) = a := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb' 0 64 (b ++ a) i, decide_eq_true hi, Bool.true_and,
      Nat.zero_add, BitVec.getLsbD_append]; simp [hi]
  have hhi : BitVec.extractLsb' 64 64 (b ++ a) = b := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; have hn : ¬ (64 + i < 64) := by omega
    rw [BitVec.getLsbD_extractLsb' 64 64 (b ++ a) i, decide_eq_true hi, Bool.true_and,
      BitVec.getLsbD_append]; simp [hn]
  rw [hlo, hhi]

theorem leBytes128_word128_pair (a b : BitVec 64) :
    leBytes128 (word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0) = leBytes64 a ++ leBytes64 b := by
  unfold word128OfBytesLE; rw [Nat.zero_add, word64_pair_8, word64_pair_0]; exact leBytes128_concat a b

theorem align8_add (p : BitVec 64) (off : Nat) (hal : p.toNat % 8 = 0) (ho : off % 8 = 0)
    (hb : p.toNat + off < 2 ^ 64) : (p + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt hb]; omega

theorem reaches_perm_mat1 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P C R Rest : SepProp}
    {post : BitVec 64 → SepProp} (hk : Reaches onExit pc (C ∗ R ∗ (P ∗ Rest)) post) :
    Reaches onExit pc (P ∗ (C ∗ R ∗ Rest)) post :=
  Reaches.mono_pre (by sep_perm) hk

theorem reaches_pull_exists_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (α : Type) {F : α → SepProp} {C Regs Tail Rest : SepProp} {post : BitVec 64 → SepProp}
    (hperm : Tail ⊢ (∃ₛ x : α, F x) ∗ Rest)
    (hk : ∀ x : α, Reaches onExit pc (C ∗ Regs ∗ (F x ∗ Rest)) post) :
    Reaches onExit pc (C ∗ Regs ∗ Tail) post := by
  refine Reaches.mono_pre (sepConj_mono_right C (sepConj_mono_right Regs hperm)) ?_
  have heq : (C ∗ Regs ∗ ((∃ₛ x : α, F x) ∗ Rest)) = (∃ₛ x : α, C ∗ Regs ∗ (F x ∗ Rest)) := by
    rw [sepExists_sepConj_left, Carbon.sepConj_comm Regs (∃ₛ x, _), sepExists_sepConj_left,
        Carbon.sepConj_comm C (∃ₛ x, _), sepExists_sepConj_left]
    congr 1; funext x; sep_perm
  rw [heq]; exact Reaches.exists_left hk

theorem reaches_pull_pure_after_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {φ : Prop} {F C Regs Rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : φ → Reaches onExit pc (C ∗ Regs ∗ (F ∗ Rest)) post) :
    Reaches onExit pc (C ∗ Regs ∗ ((⌜φ⌝ ∗ F) ∗ Rest)) post := by
  have heq : (C ∗ Regs ∗ ((⌜φ⌝ ∗ F) ∗ Rest)) = (⌜φ⌝ ∗ (C ∗ Regs ∗ (F ∗ Rest))) := by sep_perm
  rw [heq]; exact Reaches.pure_left hk

private theorem reaches_perm_mat4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P1 P2 P3 P4 C R Rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (C ∗ R ∗ (P1 ∗ P2 ∗ P3 ∗ P4 ∗ Rest)) post) :
    Reaches onExit pc (P4 ∗ (P3 ∗ (P2 ∗ (P1 ∗ (C ∗ R ∗ Rest))))) post :=
  Reaches.mono_pre (by sep_perm) hk

/-- Extract both 8-byte alignment and the `.discarded` `.abs64` slot from an 8-aligned `.data.rel.ro` atom. -/
theorem rodata_slot_both {atom : ObjDataAtom} {pl : LinkPlacement} {off : Nat} {tgt : TargetRef}
    (halign8 : atom.align.max 1 % 8 = 0 := by decide)
    (hall : atom.relocs.all (fun r => r.kind == .abs64) = true := by decide)
    (hdisj : atom.relocs.all (fun r => decide (off ≤ r.offset ∨ r.offset + 8 ≤ off)) = true := by decide)
    (hrel : relocSiteAt atom.relocs off =
      some { offset := off, kind := .abs64, target := tgt, addend := 0 } := by decide)
    (hoff8 : off + 8 ≤ atom.size := by decide) (hoff_m8 : off % 8 = 0 := by decide)
    (_hsz_lt : atom.size < 2 ^ 48 := by decide) :
    RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 8 = 0⌝ ∗
      ptsToU64 (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded (pl.targetBase tgt) := by
  refine Entails.trans (Entails.of_eq (Carbon.pers_dup _)) (Carbon.sepConj_mono ?_ ?_)
  · refine Entails.trans (roDataAtomLoaded_bounds atom pl) (Carbon.pure_elim fun ⟨hal, hb⟩ => pure_intro ?_)
    have hal8 : (pl.atomAddr atom.id).toNat % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp
      (Nat.dvd_trans (Nat.dvd_iff_mod_eq_zero.mpr halign8) (Nat.dvd_iff_mod_eq_zero.mpr hal))
    exact align8_add _ off hal8 hoff_m8 (by omega)
  · exact roDataAtomLoaded_abs64_target_slot hall hdisj hrel hoff8

private theorem cap_ne_neg1 {n : Nat} (hn : n ≤ MAX_MALLOC_REQ) :
    BitVec.ofNat 64 n ≠ 0xffffffffffffffff#64 := by
  intro heq; have ht := congrArg BitVec.toNat heq; dsimp [MAX_MALLOC_REQ] at hn
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at ht
  change n = 2 ^ 64 - 1 at ht; omega

/-- Materialized `String` state after writing `bs` into a fresh `String::new()` `(0, 1, 0)`. -/
@[expose] def FreshStringWritten {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (bs : List (BitVec 8)) (pa sa : Nat) : SepProp :=
  ∃ₛ (capVal ptrVal : BitVec 64) (pa' sa' : Nat) (extra : SepProp),
    ⌜capVal ≠ 0xffffffffffffffff#64 ∧ ptrVal.toNat + bs.length ≤ 2 ^ 64 ∧ pa' ≤ pa ∧ sa' ≤ sa⌝ ∗
    ptsToU64 selfPtr .full capVal ∗ ptsToU64 (selfPtr + 8#64) .full ptrVal ∗
    ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    ptsTo ptrVal .full bs ∗ m.Heap pa' sa' ∗ extra

/-- Contract for `<String as core::fmt::Write>::write_str` starting from `String::new()` `(0, 1#64, 0)`. -/
@[expose] def stringWriteStrFreshSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr strPtr : BitVec 64) (sdq : Dfrac)
    (bs : List (BitVec 8)) (pa sa : Nat) : AbiSpec where
  stackNeed := 160 + m.mallocStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowCap 0 bs.length
    ⌜rb.x0 = selfPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length < 2 ^ 63 ∧
      (0 < bs.length → newCap ≤ MAX_MALLOC_REQ ∧ mallocPhysCost newCap ≤ pa ∧ mallocSlotsCost newCap ≤ sa)⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full 1#64 ∗
    ptsToU64 (selfPtr + 16#64) .full 0#64 ∗ ptsTo strPtr sdq bs ∗ m.Heap pa sa
  post := fun _ rb' =>
    ptsTo strPtr sdq bs ∗ ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ FreshStringWritten m selfPtr bs pa sa

@[local simp] theorem stringWriteStrFreshSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (s sp : BitVec 64) (d : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    (stringWriteStrFreshSpec m s sp d bs pa sa).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[local simp] theorem stringWriteStrFreshSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (s sp : BitVec 64) (d : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    (stringWriteStrFreshSpec m s sp d bs pa sa).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

abbrev stringWriteStrAtom :=
  rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom

set_option maxRecDepth 4000 in
/-- `AbiCallOk` for `<String as core::fmt::Write>::write_str` on a fresh `String` `(0, 1#64, 0)`. -/
theorem string_write_str_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat)
    (hplRt : RuntimePlacement pl) (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxRt : ctx ⊢ RuntimeLoadedCtx pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hctxEx : ctx ⊢ PanicHookExtraCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr stringWriteStrAtom.id) ctx
      (stringWriteStrFreshSpec m selfPtr strPtr sdq bs pa sa) := by
  have hcode : ctx ⊢ CodeAtomLoaded stringWriteStrAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk1; sep_cancel)
  have hven_mc := hplPh.no_veneers stringWriteStrAtom.id 0x3c
  have hven_dr := hplPh.no_veneers stringWriteStrAtom.id 0x74
  let cap := 160 + m.mallocStackNeed
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [stringWriteStrFreshSpec]
  refine Reaches.mono_pre (P' :=
    ⌜rb.x0 = selfPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length < 2 ^ 63 ∧
      (0 < bs.length → rawVecGrowCap 0 bs.length ≤ MAX_MALLOC_REQ ∧
        mallocPhysCost (rawVecGrowCap 0 bs.length) ≤ pa ∧
        mallocSlotsCost (rawVecGrowCap 0 bs.length) ≤ sa)⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToU64 selfPtr .full 0#64 ∗
      ptsToU64 (selfPtr + 8#64) .full 1#64 ∗ ptsToU64 (selfPtr + 16#64) .full 0#64 ∗
      ptsTo strPtr sdq bs ∗ m.Heap pa sa)) (by sep_perm) (Reaches.pure_left ?_)
  rintro ⟨hx0, hx1, hx2, hself_al, hself_bnd, hstr_bnd, hlen_lt, hcost⟩
  subst hx0; subst hx1
  have _hs8_al : (rb.x0 + 8#64).toNat % 8 = 0 := align8_add rb.x0 8 hself_al rfl (by omega)
  have _hs16_al : (rb.x0 + 16#64).toNat % 8 = 0 := align8_add rb.x0 16 hself_al rfl (by omega)
  sym_stack_alloc 48; sym_steps 10; rw [hx2]
  by_cases hpos : 0 < bs.length
  · rcases hcost hpos with ⟨hreq_max, hphys_ok, hslots_ok⟩
    have hlen_bv : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
      simp [Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64)]
    have hhi : 0#64 < BitVec.ofNat 64 bs.length := by
      rw [BitVec.lt_def, hlen_bv]; exact hpos
    sym_branch hbhi
    · sym_steps 6
      have hcg : 1 * VerifiedLibraries.RustStd.rawVecGrowCapGen 1 0 (0 + (BitVec.ofNat 64 bs.length).toNat) =
          rawVecGrowCap 0 bs.length := by
        rw [Nat.one_mul, Nat.zero_add, hlen_bv, rawVecGrowCapGen_eq_u8]
      have hreq_max' : 1 * VerifiedLibraries.RustStd.rawVecGrowCapGen 1 0 (0 + (BitVec.ofNat 64 bs.length).toNat) ≤
          MAX_MALLOC_REQ := by rw [hcg]; exact hreq_max
      have hphys_ok' : mallocPhysCost (1 * VerifiedLibraries.RustStd.rawVecGrowCapGen 1 0
          (0 + (BitVec.ofNat 64 bs.length).toNat)) ≤ pa := by rw [hcg]; exact hphys_ok
      have hslots_ok' : mallocSlotsCost (1 * VerifiedLibraries.RustStd.rawVecGrowCapGen 1 0
          (0 + (BitVec.ofNat 64 bs.length).toNat)) ≤ sa := by rw [hcg]; exact hslots_ok
      have hdr : AbiCallOk onExit
          (pl.atomAddr LibsignalBinary.Generated.PanicHook.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id)
          ctx (doReserveFreshSpec m.Heap m.Block rb.x0 1#64 1 1 pa sa m.mallocStackNeed) := by
        rw [hplEx.alias_do_reserve]
        exact do_reserve_fresh_atom_ok m rb.x0 1#64 1 1 pa sa m.mallocStackNeed
          (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk3; sep_cancel))
          (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk3; sep_cancel))
          (hplPh.no_veneers _ _) (hplPh.no_veneers _ _) (hplPh.no_veneers _ _)
          (rust_no_alloc_shim_in_runtime_ctx hplRt hctxRt)
          (rust_alloc_in_runtime_ctx m pa sa hplRt hctxRt hm)
      sym_call hdr
      simp only [Nat.zero_add, Nat.one_mul, hlen_bv, rawVecGrowCapGen_eq_u8]
      refine reaches_pull_exists_raw (BitVec 64) (by sep_cancel; exact Entails.rfl) fun newPtr => ?_
      refine reaches_pull_pure_after_regs fun ⟨_, _, _, hnp_bnd⟩ => ?_
      have hge : bs.length ≤ rawVecGrowCap 0 bs.length := by
        rw [← rawVecGrowCapGen_eq_u8]; exact rawVecGrowCapGen_ge_req 1 0 bs.length
      have hsplit_u : ptsToUninit newPtr (rawVecGrowCap 0 bs.length) =
          (ptsToUninit newPtr bs.length ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (rawVecGrowCap 0 bs.length - bs.length)) := by
        conv => lhs; rw [show rawVecGrowCap 0 bs.length = bs.length + (rawVecGrowCap 0 bs.length - bs.length) by omega]
        exact ptsToUninit_add (by omega)
      (conv => arg 3; rw [hsplit_u])
      sym_steps 6
      have hmc_dst : newPtr.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by rw [hlen_bv]; omega
      have hmc_src : rb.x1.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by rw [hlen_bv]; exact hstr_bnd
      have hmcpy := AbiCallOk.mono_ctx
        (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel))
        (memcpy_uninit_sym_ok (onExit := onExit) sdq bs hplEx.sym_memcpy)
      sym_call hmcpy
      sym_steps 6; norm_regs
      simp only [readSlice_zero_leBytes64_pair, word64_pair_0, word64_pair_8]
      sym_stack_free
      try rw [show ∀ C R T : SepProp, StackBelow rb.sp cap ∗ C ∗ R ∗ T = C ∗ R ∗ StackBelow rb.sp cap ∗ T from
        fun _ _ _ => by sep_perm]
      refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (Q2 := ptsTo rb.x1 sdq bs ∗
          ⌜(BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
              BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)))).truncate 32 = 0#32⌝ ∗
          FreshStringWritten m rb.x0 bs pa sa) ?_))) ?_
      · dsimp only [memcpyUninitSpec, FreshStringWritten]
        refine Entails.trans (by sep_perm : _ ⊢ ptsTo rb.x1 sdq bs ∗
          (ptsToU64 rb.x0 .full (BitVec.ofNat 64 (rawVecGrowCap 0 bs.length)) ∗
            ptsToU64 (rb.x0 + 8#64) .full newPtr ∗
            ptsToU64 (rb.x0 + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
            ptsTo newPtr .full bs ∗
            m.Heap (pa - mallocPhysCost (rawVecGrowCap 0 bs.length))
              (sa - mallocSlotsCost (rawVecGrowCap 0 bs.length)) ∗
            (ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (rawVecGrowCap 0 bs.length - bs.length) ∗
              m.Block newPtr (rawVecGrowCap 0 bs.length) ∗ ⌜rb_ret.x0 = newPtr⌝))) ?_
        sep_cancel
        refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 (rawVecGrowCap 0 bs.length)))
        refine Entails.trans ?_ (sepExists_intro _ newPtr)
        refine Entails.trans ?_ (sepExists_intro _ (pa - mallocPhysCost (rawVecGrowCap 0 bs.length)))
        refine Entails.trans ?_ (sepExists_intro _ (sa - mallocSlotsCost (rawVecGrowCap 0 bs.length)))
        refine Entails.trans ?_ (sepExists_intro _
          (ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (rawVecGrowCap 0 bs.length - bs.length) ∗
            m.Block newPtr (rawVecGrowCap 0 bs.length)))
        exact pure_sepConj_intro_left ⟨cap_ne_neg1 hreq_max, by omega, Nat.sub_le _ _, Nat.sub_le _ _⟩ (by sep_perm)
      · sym_ret
    · exact False.elim (of_decide_eq_false hbhi hhi)
  · have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hbs0; dsimp only [List.length_nil]
    sym_branch hbhi; sym_branch hcbz; sym_steps 6; norm_regs
    simp only [readSlice_zero_leBytes64_pair, word64_pair_0, word64_pair_8]
    sym_stack_free
    refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (Q2 := ptsTo rb.x1 sdq [] ∗
        ⌜(BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
            BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)))).truncate 32 = 0#32⌝ ∗
        FreshStringWritten m rb.x0 [] pa sa) ?_))) ?_
    · dsimp only [FreshStringWritten, List.length_nil]
      refine Entails.trans (by sep_perm : _ ⊢ ptsTo rb.x1 sdq [] ∗
        (ptsToU64 rb.x0 .full 0#64 ∗ ptsToU64 (rb.x0 + 8#64) .full 1#64 ∗
          ptsToU64 (rb.x0 + 16#64) .full 0#64 ∗ m.Heap pa sa)) ?_
      sep_cancel
      refine Entails.trans ?_ (sepExists_intro _ 0#64)
      refine Entails.trans ?_ (sepExists_intro _ 1#64)
      refine Entails.trans ?_ (sepExists_intro _ pa)
      refine Entails.trans ?_ (sepExists_intro _ sa)
      refine Entails.trans ?_ (sepExists_intro _ emp)
      rw [ptsTo_nil]
      exact pure_sepConj_intro_left ⟨by decide, by decide, Nat.le_refl _, Nat.le_refl _⟩ (by sep_perm)
    · sym_ret

/-! ## 2. `Formatter::pad`, `FormatStringPayload::get`, & `StaticStrPayload::get` -/

private theorem flags_default_mask_zero :
    (BitVec.zeroExtend 64 defaultFmtFlags &&& 0x1800000018000000#64).truncate 32 = 0#32 := by decide

private def padFreshStringSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (fmtPtr selfPtr strPtr : BitVec 64) (sdq : Dfrac)
    (bs : List (BitVec 8)) (pa sa : Nat) : AbiSpec where
  stackNeed := 160 + m.mallocStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowCap 0 bs.length
    ⌜rb.x0 = fmtPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length < 2 ^ 63 ∧
      (0 < bs.length → newCap ≤ MAX_MALLOC_REQ ∧ mallocPhysCost newCap ≤ pa ∧ mallocSlotsCost newCap ≤ sa)⌝ ∗
    ptsTo fmtPtr .full (formatterBytes selfPtr
      (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_101Atom.id) defaultFmtFlags 0#16 0#16) ∗
    ptsTo strPtr sdq bs ∗ ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full 1#64 ∗
    ptsToU64 (selfPtr + 16#64) .full 0#64 ∗ m.Heap pa sa
  post := fun _ rb' =>
    ptsTo fmtPtr .full (formatterBytes selfPtr
      (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_101Atom.id) defaultFmtFlags 0#16 0#16) ∗
    ptsTo strPtr sdq bs ∗ ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ FreshStringWritten m selfPtr bs pa sa

set_option maxRecDepth 8000 in
private theorem pad_fresh_string_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (fmtPtr selfPtr strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat)
    (hplRt : RuntimePlacement pl) (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxRt : ctx ⊢ RuntimeLoadedCtx pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hctxEx : ctx ⊢ PanicHookExtraCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad") ctx
      (padFreshStringSpec m fmtPtr selfPtr strPtr sdq bs pa sa) := by
  let cap := 160 + m.mallocStackNeed
  let vtPtr := pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_101Atom.id
  have hcode : ctx ⊢ CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom pl :=
    Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)
  have hslot_both : ctx ⊢ ⌜(vtPtr + 24#64).toNat % 8 = 0⌝ ∗
      ptsTo (vtPtr + 24#64) .discarded (leBytes64 (pl.atomAddr stringWriteStrAtom.id)) := by
    simpa [vtPtr, ptsToU64, Carbon.ObjLink.LinkPlacement.targetBase] using Entails.trans
      (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk3; sep_cancel))
      (rodata_slot_both (atom := lanon_1699e6c0cf99637dfdb5a66151c647f0_101Atom) (off := 24)
        (tgt := .atom stringWriteStrAtom.id 0))
  have hws := string_write_str_fresh_atom_ok m selfPtr strPtr sdq bs pa sa hplRt hplPh hplEx hctxRt hctxPh hctxEx hm
  rw [hplEx.sym_fmt_pad]; apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [padFreshStringSpec, formatterBytes]
  refine Reaches.mono_pre (P' := ⌜(vtPtr + 24#64).toNat % 8 = 0⌝ ∗ _)
    (Entails.trans (Carbon.assert_pure_left (Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢ ctx ∗ _)
      (Entails.trans (Carbon.sepConj_elim_left _ _) (Entails.trans hslot_both (Carbon.sepConj_elim_left _ _))))) Entails.rfl)
    (Reaches.pure_left fun _hvt_al => ?_)
  refine Reaches.mono_pre (P' :=
    ⌜rb.x0 = fmtPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length < 2 ^ 63 ∧
      (0 < bs.length → rawVecGrowCap 0 bs.length ≤ MAX_MALLOC_REQ ∧
        mallocPhysCost (rawVecGrowCap 0 bs.length) ≤ pa ∧
        mallocSlotsCost (rawVecGrowCap 0 bs.length) ≤ sa)⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      ptsTo fmtPtr .full (leBytes64 selfPtr ++ (leBytes64 vtPtr ++
        (leBytes32 defaultFmtFlags ++ (leBytes16 0#16 ++ leBytes16 0#16)))) ∗
      ptsTo strPtr sdq bs ∗ ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full 1#64 ∗
      ptsToU64 (selfPtr + 16#64) .full 0#64 ∗ m.Heap pa sa)) (by sep_perm) (Reaches.pure_left ?_)
  rintro ⟨hx0, hx1, hx2, hfmt_al, hfmt_bnd, hself_al, hself_bnd, hstr_bnd, hlen_lt, hcost⟩
  subst hx0
  have _hf16 : (rb.x0 + 16#64).toNat % 4 = 0 := by have := align8_add rb.x0 16 hfmt_al rfl (by omega); omega
  apply Reaches.with_ctx_ptsTo_discarded (Entails.trans hslot_both (sepConj_elim_right _ _))
  sym_stack_alloc 80; sym_steps 10; sym_branch hbeq
  sym_step; simp only [readSlice_zero_leBytes64_pair_append, word64_pair_0, word64_pair_8]
  sym_steps 8; simp only [readSlice_zero_leBytes64_pair, word64_pair_0, word64_pair_8]
  sym_stack_free
  rw [show ∀ A B C : SepProp, StackBelow rb.sp cap ∗ A ∗ B ∗ C = A ∗ B ∗ (StackBelow rb.sp cap ∗ C)
    from fun _ _ _ => by sep_perm]
  refine step_atom_jump_br (atom := rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom)
    (pl := pl) (off := 0x268) (rn := .gpr 3#5) (entry := pl.atomAddr stringWriteStrAtom.id)
    (R := ptsTo rb.x0 .full (leBytes64 selfPtr ++ (leBytes64 vtPtr ++
        (leBytes32 defaultFmtFlags ++ (leBytes16 0#16 ++ leBytes16 0#16)))) ∗
      ptsTo (vtPtr + 24#64) .discarded (leBytes64 (pl.atomAddr stringWriteStrAtom.id)))
    (rb0 := rb) (cap := cap)
    ?_ ?_ hcode (by decide) (by decide) (by decide) (by decide) (by decide)
    ?_ ?_ (Nat.le_refl _) hws ?_ ?_ ?_
  · dsimp only [stringWriteStrFreshSpec]
    exact intro_pure_in_tail_pre ⟨rfl, hx1, hx2, hself_al, hself_bnd, hstr_bnd, hlen_lt, hcost⟩ (by sep_perm)
  · intro _ _; dsimp only [stringWriteStrFreshSpec]
    exact Entails.trans
      (by dsimp only [vtPtr]; sep_perm : _ ⊢ ptsTo (vtPtr + 24#64) .discarded
        (leBytes64 (pl.atomAddr stringWriteStrAtom.id)) ∗ _)
      (sepConj_elim_right _ _)
  all_goals first | rfl | exact hsp | exact {}

/-- `Runtime.<&str as Display>::fmt` writing `bs` into a fresh `String` via `lanon_101Atom`. -/
theorem ref_str_display_fresh_string_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (refPtr strPtr fmtPtr selfPtr : BitVec 64) (rdq sdq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat)
    (href_al : refPtr.toNat % 8 = 0) (href_bnd : refPtr.toNat + 16 ≤ 2 ^ 64)
    (hfmt_al : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 24 ≤ 2 ^ 64)
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64) (hlen_lt : bs.length < 2 ^ 63)
    (hcost : 0 < bs.length → rawVecGrowCap 0 bs.length ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost (rawVecGrowCap 0 bs.length) ≤ pa ∧
      mallocSlotsCost (rawVecGrowCap 0 bs.length) ≤ sa)
    (hplRt : RuntimePlacement pl) (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxRt : ctx ⊢ RuntimeLoadedCtx pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hctxEx : ctx ⊢ PanicHookExtraCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom.id) ctx
      (fmtOneCbArgSpec (160 + m.mallocStackNeed)
        (ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗ ptsTo strPtr sdq bs)
        (ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full 1#64 ∗
          ptsToU64 (selfPtr + 16#64) .full 0#64 ∗ m.Heap pa sa)
        (fun failed => ⌜failed = false⌝ ∗ FreshStringWritten m selfPtr bs pa sa)
        refPtr fmtPtr selfPtr (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_101Atom.id)) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom pl :=
    Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)
  have hpad := pad_fresh_string_sym_ok m fmtPtr selfPtr strPtr sdq bs pa sa hplRt hplPh hplEx hctxRt hctxPh hctxEx hm
  have hven := hplPh.no_veneers rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom.id 0x0c
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [fmtOneCbArgSpec]
  refine Reaches.mono_pre (P' :=
    ⌜rb.x0 = refPtr ∧ rb.x1 = fmtPtr⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (160 + m.mallocStackNeed) ∗
      ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗ ptsTo strPtr sdq bs ∗
      ptsTo fmtPtr .full (formatterBytes selfPtr
        (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_101Atom.id) defaultFmtFlags 0#16 0#16) ∗
      ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full 1#64 ∗
      ptsToU64 (selfPtr + 16#64) .full 0#64 ∗ m.Heap pa sa)) (by sep_perm) (Reaches.pure_left ?_)
  rintro ⟨hx0, hx1⟩; subst hx0; sym_steps 3; sym_jump
  refine exec_abi_tail_jump (rb0 := rb)
    (R := ptsTo rb.x0 rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)))
    ?_ ?_ hsp (Nat.le_refl _) hpad ?_ ?_ ?_
  · dsimp only [padFreshStringSpec]
    exact intro_pure_in_tail_pre
      ⟨hx1, rfl, rfl, hfmt_al, hfmt_bnd, hself_al, hself_bnd, hstr_bnd, hlen_lt, hcost⟩ (by sep_perm)
  · intro rb' _; dsimp only [padFreshStringSpec]
    refine Entails.trans ?_
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepExists_intro (fun f => ⌜rb'.x0.truncate 32 = (if f then 1#32 else 0#32)⌝ ∗
          ⌜f = false⌝ ∗ FreshStringWritten m selfPtr bs pa sa) false))))
    sep_cancel
  all_goals first | rfl | exact {}

/-- Contract for `<FormatStringPayload as PanicPayload>::get` materializing `[0xc0, 0x00]` `&str`. -/
@[expose] def formatStringPayloadGetSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (payPtr closurePtr argsPtr templatePtr fmtArgsPtr refPtr strPtr : BitVec 64)
    (cdq adq tdq fadq rdq sdq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) : AbiSpec where
  stackNeed := 352 + m.mallocStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowCap 0 bs.length
    ⌜rb.x0 = payPtr ∧ payPtr.toNat % 8 = 0 ∧ payPtr.toNat + 32 ≤ 2 ^ 64 ∧
      closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 8 ≤ 2 ^ 64 ∧
      argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 16 ≤ 2 ^ 64 ∧ templatePtr.toNat + 2 ≤ 2 ^ 64 ∧
      fmtArgsPtr.toNat % 8 = 0 ∧ fmtArgsPtr.toNat + 16 ≤ 2 ^ 64 ∧
      refPtr.toNat % 8 = 0 ∧ refPtr.toNat + 16 ≤ 2 ^ 64 ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63 ∧
      (0 < bs.length → newCap ≤ MAX_MALLOC_REQ ∧ mallocPhysCost newCap ≤ pa ∧ mallocSlotsCost newCap ≤ sa)⌝ ∗
    ptsToU64 payPtr .full 0xffffffffffffffff#64 ∗ ptsToUninit (payPtr + 8#64) 16 ∗
    ptsToU64 (payPtr + 24#64) .full closurePtr ∗ ptsToU64 closurePtr cdq argsPtr ∗
    ptsTo argsPtr adq (leBytes64 templatePtr ++ leBytes64 fmtArgsPtr) ∗
    ptsTo templatePtr tdq [0xc0#8, 0x00#8] ∗
    ptsTo fmtArgsPtr fadq (leBytes64 refPtr ++
      leBytes64 (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom.id)) ∗
    ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
    ptsTo strPtr sdq bs ∗ m.Heap pa sa
  post := fun _ rb' =>
    ⌜rb'.x0 = payPtr ∧ rb'.x1 = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_767Atom.id⌝ ∗
    ptsToU64 (payPtr + 24#64) .full closurePtr ∗ ptsToU64 closurePtr cdq argsPtr ∗
    ptsTo argsPtr adq (leBytes64 templatePtr ++ leBytes64 fmtArgsPtr) ∗
    ptsTo templatePtr tdq [0xc0#8, 0x00#8] ∗
    ptsTo fmtArgsPtr fadq (leBytes64 refPtr ++
      leBytes64 (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom.id)) ∗
    ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
    ptsTo strPtr sdq bs ∗
    ∃ₛ (capVal ptrVal : BitVec 64) (pa' sa' : Nat) (extra : SepProp),
      ⌜capVal ≠ 0xffffffffffffffff#64 ∧ ptrVal.toNat + bs.length ≤ 2 ^ 64 ∧ pa' ≤ pa ∧ sa' ≤ sa⌝ ∗
      ptsToU64 payPtr .full capVal ∗
      ptsTo (payPtr + 8#64) .full (leBytes64 ptrVal ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      ptsTo ptrVal .full bs ∗ m.Heap pa' sa' ∗ extra

@[local simp] theorem formatStringPayloadGetSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pp cp ap tp fap rp sp : BitVec 64) (c1 c2 c3 c4 c5 c6 : Dfrac)
    (bs : List (BitVec 8)) (pa sa : Nat) :
    (formatStringPayloadGetSpec m pp cp ap tp fap rp sp c1 c2 c3 c4 c5 c6 bs pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[local simp] theorem formatStringPayloadGetSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pp cp ap tp fap rp sp : BitVec 64) (c1 c2 c3 c4 c5 c6 : Dfrac)
    (bs : List (BitVec 8)) (pa sa : Nat) :
    (formatStringPayloadGetSpec m pp cp ap tp fap rp sp c1 c2 c3 c4 c5 c6 bs pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

set_option maxRecDepth 4000 in
/-- `AbiCallOk` for `<FormatStringPayload as PanicPayload>::get` (`sym_ph_21`). -/
theorem format_string_payload_get_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (payPtr closurePtr argsPtr templatePtr fmtArgsPtr refPtr strPtr : BitVec 64)
    (cdq adq tdq fadq rdq sdq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat)
    (hplRt : RuntimePlacement pl) (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxRt : ctx ⊢ RuntimeLoadedCtx pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hctxEx : ctx ⊢ PanicHookExtraCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit
      (pl.symAddr "_RNvXs_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB4_19FormatStringPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3get")
      ctx (formatStringPayloadGetSpec m payPtr closurePtr argsPtr templatePtr fmtArgsPtr refPtr strPtr
        cdq adq tdq fadq rdq sdq bs pa sa) := by
  let fspAtom := rNvXs_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB4_19FormatStringPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom
  rw [hplPh.sym_ph_21]
  have hcode : ctx ⊢ CodeAtomLoaded fspAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk1; sep_cancel)
  have hslot_both : ctx ⊢
      ⌜(pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_101Atom.id + 24#64).toNat % 8 = 0⌝ ∗
      ptsTo (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_101Atom.id + 24#64) .discarded
        (leBytes64 (pl.atomAddr stringWriteStrAtom.id)) := by
    simpa [ptsToU64, Carbon.ObjLink.LinkPlacement.targetBase] using Entails.trans
      (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk3; sep_cancel))
      (rodata_slot_both (atom := lanon_1699e6c0cf99637dfdb5a66151c647f0_101Atom) (off := 24)
        (tgt := .atom stringWriteStrAtom.id 0))
  have hven : pl.veneerAt
      rNvXs_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB4_19FormatStringPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom.id 92 = none :=
    hplPh.no_veneers _ _
  let cap := 352 + m.mallocStackNeed
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [formatStringPayloadGetSpec]
  refine Reaches.mono_pre (P' :=
    ⌜(pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_101Atom.id + 24#64).toNat % 8 = 0⌝ ∗ _)
    (Entails.trans (Carbon.assert_pure_left (Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢ ctx ∗ _)
      (Entails.trans (Carbon.sepConj_elim_left _ _) (Entails.trans hslot_both (Carbon.sepConj_elim_left _ _))))) Entails.rfl)
    (Reaches.pure_left fun hvt_al => ?_)
  refine Reaches.mono_pre (P' :=
    ⌜rb.x0 = payPtr ∧ payPtr.toNat % 8 = 0 ∧ payPtr.toNat + 32 ≤ 2 ^ 64 ∧
      closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 8 ≤ 2 ^ 64 ∧
      argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 16 ≤ 2 ^ 64 ∧ templatePtr.toNat + 2 ≤ 2 ^ 64 ∧
      fmtArgsPtr.toNat % 8 = 0 ∧ fmtArgsPtr.toNat + 16 ≤ 2 ^ 64 ∧
      refPtr.toNat % 8 = 0 ∧ refPtr.toNat + 16 ≤ 2 ^ 64 ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63 ∧
      (0 < bs.length → rawVecGrowCap 0 bs.length ≤ MAX_MALLOC_REQ ∧
        mallocPhysCost (rawVecGrowCap 0 bs.length) ≤ pa ∧
        mallocSlotsCost (rawVecGrowCap 0 bs.length) ≤ sa)⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      ptsToU64 payPtr .full 0xffffffffffffffff#64 ∗ ptsToUninit (payPtr + 8#64) 16 ∗
      ptsToU64 (payPtr + 24#64) .full closurePtr ∗ ptsToU64 closurePtr cdq argsPtr ∗
      ptsTo argsPtr adq (leBytes64 templatePtr ++ leBytes64 fmtArgsPtr) ∗
      ptsTo templatePtr tdq [0xc0#8, 0x00#8] ∗
      ptsTo fmtArgsPtr fadq (leBytes64 refPtr ++
        leBytes64 (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom.id)) ∗
      ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      ptsTo strPtr sdq bs ∗ m.Heap pa sa)) (by sep_perm) (Reaches.pure_left ?_)
  rintro ⟨hx0, hpay_al, hpay_bnd, hcl_al, hcl_bnd, hargs_al, hargs_bnd, htpl_bnd,
    hfa_al, hfa_bnd, href_al, href_bnd, hstr_bnd, hlen_lt, hcost⟩
  subst hx0
  have _hp8_al : (rb.x0 + 8#64).toNat % 8 = 0 := align8_add rb.x0 8 hpay_al rfl (by omega)
  have _hp16_al : (rb.x0 + 16#64).toNat % 8 = 0 := align8_add rb.x0 16 hpay_al rfl (by omega)
  have _hp24_al : (rb.x0 + 24#64).toNat % 8 = 0 := align8_add rb.x0 24 hpay_al rfl (by omega)
  sym_stack_alloc 80; sym_steps 6; sym_branch hcmn; sym_steps 10; norm_regs
  simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]
  have hsp_sub : (rb.sp - 80#64).toNat = rb.sp.toNat - 80 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)
  have hsp_lt : rb.sp.toNat < 2 ^ 64 := rb.sp.isLt
  let selfPtr := (rb.sp - 80#64) + 24#64
  have hself_toNat : selfPtr.toNat = rb.sp.toNat - 80 + 24 := by
    change ((rb.sp - 80#64) + 24#64).toNat = _
    rw [BitVec.toNat_add, hsp_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 24 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : rb.sp.toNat - 80 + 24 < 2 ^ 64)]
  have hsplit_s24 : ptsTo ((rb.sp - 80#64) + 24#64) .full (leBytes64 0#64 ++ leBytes64 1#64) =
      (ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full 1#64) :=
    ptsTo_append (addr := selfPtr) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 1#64) (by decide)
  have hs40_eq : (rb.sp - 80#64) + 40#64 = selfPtr + 16#64 := by dsimp [selfPtr]; rw [BitVec.add_assoc]; rfl
  (conv => arg 3; rw [hsplit_s24, hs40_eq])
  have hfw := fmt_write_one_cb_sym_ok (160 + m.mallocStackNeed)
    (ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗ ptsTo strPtr sdq bs)
    (ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full 1#64 ∗
      ptsToU64 (selfPtr + 16#64) .full 0#64 ∗ m.Heap pa sa)
    (fun failed => ⌜failed = false⌝ ∗ FreshStringWritten m selfPtr bs pa sa)
    selfPtr (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_101Atom.id)
    (pl.atomAddr stringWriteStrAtom.id) templatePtr tdq fmtArgsPtr refPtr
    (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom.id) fadq
    hvt_al (Entails.trans hslot_both (sepConj_elim_right _ _)) hplPh hctxPh
    (fun fmtPtr hf_al hf_bnd => ref_str_display_fresh_string_ok m refPtr strPtr fmtPtr selfPtr rdq sdq
      bs pa sa href_al href_bnd hf_al hf_bnd (by omega) (by omega) hstr_bnd hlen_lt hcost
      hplRt hplPh hplEx hctxRt hctxPh hctxEx hm)
  sym_call hfw
  dsimp only [fmtWriteOneCbSpec, FreshStringWritten]
  refine reaches_pull_exists_raw Bool (by sep_cancel; exact Entails.rfl) fun _ => ?_
  refine reaches_pull_pure_after_regs fun _ => ?_
  refine reaches_pull_pure_after_regs fun _ => ?_
  refine reaches_pull_exists_raw (BitVec 64) Entails.rfl fun capVal => ?_
  refine reaches_pull_exists_raw (BitVec 64) Entails.rfl fun ptrVal => ?_
  refine reaches_pull_exists_raw Nat Entails.rfl fun pa' => ?_
  refine reaches_pull_exists_raw Nat Entails.rfl fun sa' => ?_
  refine reaches_pull_exists_raw SepProp Entails.rfl fun extra => ?_
  refine reaches_pull_pure_after_regs fun ⟨hcap_ne, hpv_bnd, hpa_le, hsa_le⟩ => ?_
  have hmerge_sp : (ptsToU64 selfPtr .full capVal ∗ ptsToU64 (selfPtr + 8#64) .full ptrVal) =
      ptsTo selfPtr .full (leBytes64 capVal ++ leBytes64 ptrVal) :=
    (ptsTo_append (addr := selfPtr) (dq := .full) (bs1 := leBytes64 capVal) (bs2 := leBytes64 ptrVal) (by simp)).symm
  have hpay_u24 : (ptsToU64 rb.x0 .full 0xffffffffffffffff#64 ∗ ptsToUninit (rb.x0 + 8#64) 16) ⊢
      |==> (ptsToUninit rb.x0 16 ∗ ptsToUninit (rb.x0 + 16#64) 8) := by
    refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full _ _)) (Entails.trans (bupd_frame_r _ _) ?_)
    change |==> (ptsToUninit rb.x0 8 ∗ ptsToUninit (rb.x0 + 8#64) 16) ⊢ _
    rw [← ptsToUninit_add (by decide : 8 + 16 ≤ 2 ^ 64), show (8 + 16 : Nat) = 16 + 8 from rfl,
      ptsToUninit_add (by decide : 16 + 8 ≤ 2 ^ 64)]; exact Entails.rfl
  refine Reaches.bupd_left (Q := ctx ∗ regsOwn _ ∗
    (ptsToUninit rb.x0 16 ∗ ptsToUninit (rb.x0 + 16#64) 8 ∗ StackBelow (rb.sp - 80#64) (cap - 80) ∗
      ptsToUninit (rb.sp - 80#64) 16 ∗ ptsToUninit ((rb.sp - 80#64) + 16#64) 8 ∗
      ptsTo selfPtr .full (leBytes64 capVal ++ leBytes64 ptrVal) ∗
      ptsTo ((rb.sp - 80#64) + 40#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      ptsTo ((rb.sp - 80#64) + 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
      ptsTo ((rb.sp - 80#64) + 64#64) .full (leBytes64 rb.x19) ∗
      ptsToUninit ((rb.sp - 80#64 + 64#64) + 8#64) 8 ∗
      ptsToU64 (rb.x0 + 24#64) .full closurePtr ∗ ptsToU64 closurePtr cdq argsPtr ∗
      ptsTo argsPtr adq (leBytes64 templatePtr ++ leBytes64 fmtArgsPtr) ∗
      ptsTo templatePtr tdq [0xc0#8, 0x00#8] ∗
      ptsTo fmtArgsPtr fadq (leBytes64 refPtr ++
        leBytes64 (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom.id)) ∗
      ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      ptsTo strPtr sdq bs ∗ ptsTo ptrVal .full bs ∗ m.Heap pa' sa' ∗ extra))
    (by
      have hs24_split : ptsToUninit (rb.sp - 80#64) 24 =
          (ptsToUninit (rb.sp - 80#64) 16 ∗ ptsToUninit ((rb.sp - 80#64) + 16#64) 8) :=
        ptsToUninit_add (addr := rb.sp - 80#64) (m := 16) (n := 8) (by decide)
      rw [hs24_split, ← hs40_eq]
      dsimp only [ptsToU64] at hmerge_sp ⊢
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _))
      refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
        (ptsTo rb.x0 .full (leBytes64 0xffffffffffffffff#64) ∗ ptsToUninit (rb.x0 + 8#64) 16) ∗
        (ptsTo selfPtr .full (leBytes64 capVal) ∗ ptsTo (selfPtr + 8#64) .full (leBytes64 ptrVal)) ∗ _) ?_
      rw [hmerge_sp]
      exact Entails.trans (sepConj_mono_left _ hpay_u24)
        (Entails.trans (bupd_frame_r _ _) (Carbon.bupd_mono (by sep_perm)))) ?_
  refine reaches_mat_uninit rb.x0 16 (by sep_cancel; exact Entails.rfl) fun padP16 hpadP16 => ?_
  refine reaches_mat_uninit (rb.x0 + 16#64) 8 (by sep_cancel; exact Entails.rfl) fun padP8 hpadP8 => ?_
  refine reaches_mat_uninit (rb.sp - 80#64) 16 (by sep_cancel; exact Entails.rfl) fun padS16 hpadS16 => ?_
  refine reaches_mat_uninit ((rb.sp - 80#64) + 16#64) 8 (by sep_cancel; exact Entails.rfl) fun padS8 hpadS8 => ?_
  have _ := hpadP16; have _ := hpadP8; have _ := hpadS16; have _ := hpadS8
  apply reaches_perm_mat4
  dsimp [selfPtr]; sym_steps 11; norm_regs
  simp only [leBytes128_concat]
  sym_stack_free
  try rw [show ∀ C R T : SepProp, StackBelow rb.sp cap ∗ C ∗ R ∗ T = C ∗ R ∗ StackBelow rb.sp cap ∗ T from
    fun _ _ _ => by sep_perm]
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (Q2 := ⌜rb.x0 = rb.x0 ∧
        pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_767Atom.id =
          pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_767Atom.id⌝ ∗
      ptsToU64 (rb.x0 + 24#64) .full closurePtr ∗ ptsToU64 closurePtr cdq argsPtr ∗
      ptsTo argsPtr adq (leBytes64 templatePtr ++ leBytes64 fmtArgsPtr) ∗
      ptsTo templatePtr tdq [0xc0#8, 0x00#8] ∗
      ptsTo fmtArgsPtr fadq (leBytes64 refPtr ++
        leBytes64 (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom.id)) ∗
      ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      ptsTo strPtr sdq bs ∗
      ∃ₛ (capVal ptrVal : BitVec 64) (pa' sa' : Nat) (extra : SepProp),
        ⌜capVal ≠ 0xffffffffffffffff#64 ∧ ptrVal.toNat + bs.length ≤ 2 ^ 64 ∧ pa' ≤ pa ∧ sa' ≤ sa⌝ ∗
        ptsToU64 rb.x0 .full capVal ∗
        ptsTo (rb.x0 + 8#64) .full (leBytes64 ptrVal ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        ptsTo ptrVal .full bs ∗ m.Heap pa' sa' ∗ extra) ?_))) ?_
  · have hsplit_pay16 : ptsTo rb.x0 .full (leBytes64 capVal ++ leBytes64 ptrVal) =
        (ptsToU64 rb.x0 .full capVal ∗ ptsTo (rb.x0 + 8#64) .full (leBytes64 ptrVal)) :=
      ptsTo_append (addr := rb.x0) (dq := .full) (bs1 := leBytes64 capVal) (bs2 := leBytes64 ptrVal) (by simp)
    have hmerge_pay8 : (ptsTo (rb.x0 + 8#64) .full (leBytes64 ptrVal) ∗
        ptsTo (rb.x0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length))) =
        ptsTo (rb.x0 + 8#64) .full (leBytes64 ptrVal ++ leBytes64 (BitVec.ofNat 64 bs.length)) := by
      rw [← (by rw [BitVec.add_assoc]; rfl : (rb.x0 + 8#64) + 8#64 = rb.x0 + 16#64)]
      exact (ptsTo_append (addr := rb.x0 + 8#64) (dq := .full) (bs1 := leBytes64 ptrVal)
        (bs2 := leBytes64 (BitVec.ofNat 64 bs.length)) (by simp)).symm
    rw [hsplit_pay16]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 (rb.x0 + 24#64) .full closurePtr ∗ ptsToU64 closurePtr cdq argsPtr ∗
      ptsTo argsPtr adq (leBytes64 templatePtr ++ leBytes64 fmtArgsPtr) ∗
      ptsTo templatePtr tdq [0xc0#8, 0x00#8] ∗
      ptsTo fmtArgsPtr fadq (leBytes64 refPtr ++
        leBytes64 (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom.id)) ∗
      ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      ptsTo strPtr sdq bs ∗
      (ptsToU64 rb.x0 .full capVal ∗
        (ptsTo (rb.x0 + 8#64) .full (leBytes64 ptrVal) ∗
          ptsTo (rb.x0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length))) ∗
        ptsTo ptrVal .full bs ∗ m.Heap pa' sa' ∗ extra)) ?_
    rw [hmerge_pay8]; refine pure_sepConj_intro_left ⟨rfl, rfl⟩ ?_
    sep_cancel
    refine Entails.trans ?_ (sepExists_intro _ capVal)
    refine Entails.trans ?_ (sepExists_intro _ ptrVal)
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    refine Entails.trans ?_ (sepExists_intro _ extra)
    exact pure_sepConj_intro_left ⟨hcap_ne, hpv_bnd, hpa_le, hsa_le⟩ Entails.rfl
  · sym_ret

/-- Contract for `<StaticStrPayload as PanicPayload>::get` returning `(x0, &lanon_567Atom)`. -/
@[expose] def staticStrPayloadGetSpec (pl : LinkPlacement) (payPtr : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x0 = payPtr⌝
  post := fun _ rb' => ⌜rb'.x0 = payPtr ∧
    rb'.x1 = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom.id⌝

@[simp] theorem staticStrPayloadGetSpec_frameX16 (pl : LinkPlacement) (p : BitVec 64) :
    (staticStrPayloadGetSpec pl p).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem staticStrPayloadGetSpec_frameX30 (pl : LinkPlacement) (p : BitVec 64) :
    (staticStrPayloadGetSpec pl p).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `AbiCallOk` for `<StaticStrPayload as PanicPayload>::get`. -/
theorem static_str_payload_get_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (payPtr : BitVec 64) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom.id)
      ctx (staticStrPayloadGetSpec pl payPtr) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom pl :=
    Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [staticStrPayloadGetSpec]
  refine Reaches.mono_pre (P' := ⌜rb.x0 = payPtr⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 0))
    (by sep_perm) (Reaches.pure_left fun hx0 => ?_)
  subst hx0; sym_steps 2; norm_regs; sym_ret

end LibsignalBinary.Proofs.Cli.LinkPanicHookPayload
