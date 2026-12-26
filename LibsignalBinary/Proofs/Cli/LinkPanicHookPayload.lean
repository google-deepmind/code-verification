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
import LibsignalBinary.Proofs.Runtime.PanicHook.Payload
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.ABI.V2.FnSpecAt
import ProofLib.Arm64.V5
import GeneratedLean.VDec.PhV5FormatterPadDecomp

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
open AtomSep (AbiSpec AbiCallOk CodeAtomLoaded Dfrac Entails MachineRegs
  RODataAtomLoaded Reaches SepPersistent SepProp StackBelow emp
  ptsTo ptsToU64 ptsToUninit
  pure_intro pure_sepConj_elim_left pure_sepConj_intro_left regsOwn roDataAtomLoaded_bounds
  sepConj_elim_right sepConj_mono_right sepExists_elim sepExists_intro
  sepExists_sepConj_left)
open AtomSep.ObjLink (CodeAtom LinkPlacement ObjDataAtom TargetRef relocSiteAt)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (defaultFmtFlags doReserveFreshSpec
  do_reserve_fresh_atom_ok formatterBytes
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
  roDataAtomLoaded_abs64_target_slot)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt3 (fmtOneCbArgSpec fmtWriteOneCbSpec
  fmt_write_one_cb_sym_ok)
open AtomSep.ABI.V2 (CallSig)
open ProofLib.V4
open ProofLib.V4.L1 (LocMap PreservedMap)
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges (matchGprList)
open ProofLib.Arm64.V5
open ProofLib.Core.V5
open GeneratedLean.VDec.PhV5FormatterPadDecomp (
  phFormatterPad_cc phFormatterPad_ccTable phFormatterPad_hints phFormatterPad_l2
  phFormatterPad_lowerSoundWith
)

/-! ## 1. Shared Quadword / Alignment / `.data.rel.ro` Helpers & `<String as fmt::Write>::write_str` -/

@[simp]
theorem readSlice_zero_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl
@[simp]
theorem readSlice_zero_leBytes64_pair_append (a b : BitVec 64) (rest : List (BitVec 8)) :
    AtomSep.Pure.readSlice (leBytes64 a ++ (leBytes64 b ++ rest)) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold AtomSep.Pure.readSlice leBytes64; rfl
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
    rw [sepExists_sepConj_left, AtomSep.sepConj_comm Regs (∃ₛ x, _), sepExists_sepConj_left,
        AtomSep.sepConj_comm C (∃ₛ x, _), sepExists_sepConj_left]
    congr 1; funext x; sep_perm
  rw [heq]; exact Reaches.exists_left hk

theorem reaches_pull_pure_after_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {φ : Prop} {F C Regs Rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : φ → Reaches onExit pc (C ∗ Regs ∗ (F ∗ Rest)) post) :
    Reaches onExit pc (C ∗ Regs ∗ ((⌜φ⌝ ∗ F) ∗ Rest)) post := by
  have heq : (C ∗ Regs ∗ ((⌜φ⌝ ∗ F) ∗ Rest)) = (⌜φ⌝ ∗ (C ∗ Regs ∗ (F ∗ Rest))) := by sep_perm
  rw [heq]; exact Reaches.pure_left hk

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
  refine Entails.trans (Entails.of_eq (AtomSep.pers_dup _)) (AtomSep.sepConj_mono ?_ ?_)
  · refine Entails.trans (roDataAtomLoaded_bounds atom pl) (AtomSep.pure_elim fun ⟨hal, hb⟩ => pure_intro ?_)
    have hal8 : (pl.atomAddr atom.id).toNat % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp
      (Nat.dvd_trans (Nat.dvd_iff_mod_eq_zero.mpr halign8) (Nat.dvd_iff_mod_eq_zero.mpr hal))
    exact align8_add _ off hal8 hoff_m8 (by omega)
  · exact roDataAtomLoaded_abs64_target_slot hall hdisj hrel hoff8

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

#derive_abi_frames stringWriteStrFreshSpec

abbrev stringWriteStrAtom :=
  rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom

private theorem atomVeneers_of_ph {pl : LinkPlacement} {ctx : SepProp}
    (hplPh : PanicHookPlacement pl) (atom : CodeAtom) :
    ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded atom pl :=
  Entails.trans (by sep_cancel : ctx ⊢ emp)
    (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hplPh.no_veneers atom.id))

/-- `AbiCallOk` for `<String as core::fmt::Write>::write_str` on a fresh `String` `(0, 1#64, 0)`. -/
theorem string_write_str_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat)
    (hplRt : RuntimePlacement pl) (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxRt : ctx ⊢ RuntimeLoadedCtx pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hctxEx : ctx ⊢ PanicHookExtraCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr stringWriteStrAtom.id) ctx
      (stringWriteStrFreshSpec m selfPtr strPtr sdq bs pa sa) := by
  have hreserve : AbiCallOk onExit
      (pl.atomAddr LibsignalBinary.Proofs.Runtime.PanicHook.Payload.doReserveAtom.id)
      ctx (doReserveFreshSpec m.Heap m.Block selfPtr 1#64 1 1 pa sa m.mallocStackNeed) := by
    rw [LibsignalBinary.Proofs.Runtime.PanicHook.Payload.doReserveAtom, hplEx.alias_do_reserve]
    exact do_reserve_fresh_atom_ok m selfPtr 1#64 1 1 pa sa m.mallocStackNeed
      (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk3; sep_cancel))
      (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk3; sep_cancel))
      (hplPh.no_veneers _ _) (hplPh.no_veneers _ _) (hplPh.no_veneers _ _)
      (rust_no_alloc_shim_in_runtime_ctx hplRt hctxRt)
      (rust_alloc_in_runtime_ctx m pa sa hplRt hctxRt hm)
  exact LibsignalBinary.Proofs.Runtime.PanicHook.Payload.string_write_str_fresh_atom_ok
    m selfPtr strPtr sdq bs pa sa
    (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk1; sep_cancel))
    (atomVeneers_of_ph hplPh _)
    (AbiCallOk.mono_ctx
      (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel))
      (memcpy_uninit_sym_ok (onExit := onExit) sdq bs hplEx.sym_memcpy))
    hreserve

/-! ## 2. `Formatter::pad`, `FormatStringPayload::get`, & `StaticStrPayload::get` -/

private abbrev rtRefStrDispAtom :=
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom

private abbrev padAtom :=
  rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom

private def rtRefStrDisp_cc : CallConv Arm64Loc := aapcs64CallConv 2 1 0 0 false

private def rtRefStrDisp_hints : Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := [{ sym := 1
                  target := .sym "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" false
                  addend := 0
                  ccId := 0
                  stackNeed := 0
                  flavor := .sysv }]
    syms := []
    blocks := [{ off := 0
                 insnsLen := 4
                 entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [.x0, .x1]
                 spOff := 0
                 saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp rtRefStrDisp_cc
                 retState := .inReg
                 freeSlots := []
                 dead := false }] }

private def rtRefStrDisp_l1 : V4Fn :=
  { cc := 1
    entry := 0
    allocas := []
    blocks := [{ params := [.int .w64, .int .w64]
                 ops := [ .load .w64 1
                        , .pure (.const .w64 8#64) []
                        , .pure (.bin .add .w64) [3, 0]
                        , .load .w64 0
                        , .pure (.const .w64 0#64) []
                        , .pure (.bin .or .w64) [0, 5]
                        , .pure (.const .w64 0#64) []
                        , .pure (.bin .or .w64) [0, 6] ]
                 term := .tailCall 1 0 [2, 0, 4] }] }

private theorem rtRefStrDisp_check :
    checkArm64Atom rtRefStrDispAtom phFormatterPad_ccTable rtRefStrDisp_hints rtRefStrDisp_l1 = true := by
  decide +kernel

private theorem rtRefStrDisp_no_tpidr :
    checkAtomNoTpidr rtRefStrDispAtom rtRefStrDisp_hints = true := by
  decide +kernel

private theorem formatterBytes_split (fmtPtr dataPtr vtablePtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) :
    ptsTo fmtPtr fdq (formatterBytes dataPtr vtablePtr flags width prec) =
      (ptsTo fmtPtr fdq (leBytes64 dataPtr) ∗
       ptsTo (fmtPtr + 8#64) fdq (leBytes64 vtablePtr) ∗
       ptsTo (fmtPtr + 16#64) fdq (leBytes32 flags) ∗
       ptsTo (fmtPtr + 20#64) fdq (leBytes16 width ++ leBytes16 prec)) := by
  unfold formatterBytes
  rw [AtomSep.ptsTo_append (by simp [leBytes64, leBytes32, leBytes16]),
      AtomSep.ptsTo_append (by simp [leBytes64, leBytes32, leBytes16]),
      AtomSep.ptsTo_append (by simp [leBytes32, leBytes16]),
      show (leBytes64 dataPtr).length = 8 from rfl,
      show (leBytes64 vtablePtr).length = 8 from rfl,
      show (leBytes32 flags).length = 4 from rfl,
      BitVec.add_assoc, BitVec.add_assoc,
      show (8#64 : BitVec 64) + 8#64 = 16#64 by decide,
      show (16#64 : BitVec 64) + 4#64 = 20#64 by decide]

private theorem ptsTo_pair_u64 (p : BitVec 64) (dq : Dfrac) (a b : BitVec 64) :
    ptsTo p dq (leBytes64 a ++ leBytes64 b) = (ptsToU64 p dq a ∗ ptsToU64 (p + 8#64) dq b) := by
  simpa [ptsToU64, show (leBytes64 a).length = 8 from rfl] using
    AtomSep.ptsTo_append (addr := p) (dq := dq) (bs1 := leBytes64 a) (bs2 := leBytes64 b)
      (by simp [leBytes64])

private theorem abiCallOk_pull_pure {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {P : Prop} {sn : Nat} {pre : MachineRegs → SepProp}
    {post : MachineRegs → MachineRegs → SepProp}
    (h : P → AbiCallOk onExit entry ctx { stackNeed := sn, pre, post }) :
    AbiCallOk onExit entry ctx { stackNeed := sn, pre := fun rb => ⌜P⌝ ∗ pre rb, post } := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only
  refine Reaches.mono_pre
    (P' := ⌜P⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ pre rb)) (by sep_perm)
    (Reaches.pure_left fun hP => ?_)
  exact (AbiCallOk.def_iff.mp (h hP)) rb cap hsp hcap

private theorem abiCallOk_assert_ctx_pure {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {P : Prop} {spec : AbiSpec}
    (hP : ctx ⊢ ⌜P⌝) (h : P → AbiCallOk onExit entry ctx spec) :
    AbiCallOk onExit entry ctx spec := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  refine Reaches.mono_pre
    (P' := ⌜P⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb))
    (Entails.trans (AtomSep.assert_pure_left (Entails.trans (AtomSep.sepConj_elim_left _ _) hP)) Entails.rfl)
    (Reaches.pure_left fun hp => (AbiCallOk.def_iff.mp (h hp)) rb cap hsp hcap)

private theorem matchGprList1_frame {P : BitVec 64 → SepProp} {Q : List (BitVec 64) → SepProp}
    {F : SepProp} {rets : List Val}
    (h : ∀ r0, (P r0 ∗ F) ⊢ Q [r0]) :
    (matchGprList 1 rets (fun rs => match rs with | [r0] => P r0 | _ => ⌜False⌝) ∗ F) ⊢
      matchGprList 1 rets Q := by
  rcases rets with _ | ⟨r0, _ | ⟨r1, rs⟩⟩
  · dsimp only [matchGprList]; exact pure_sepConj_elim_left False.elim
  · cases r0 with
    | int w v =>
      cases w <;> try (dsimp only [matchGprList]; exact pure_sepConj_elim_left False.elim)
      exact h v
    | bool _ => dsimp only [matchGprList]; exact pure_sepConj_elim_left False.elim
    | v128 _ => dsimp only [matchGprList]; exact pure_sepConj_elim_left False.elim
  · cases r0 with
    | int w v =>
      cases w <;> dsimp only [matchGprList] <;> exact pure_sepConj_elim_left False.elim
    | bool _ => dsimp only [matchGprList]; exact pure_sepConj_elim_left False.elim
    | v128 _ => dsimp only [matchGprList]; exact pure_sepConj_elim_left False.elim

private theorem wpTerm_prog_tailCallInd_erased {onExit : ProcessOutcome → Prop}
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {tgtVar : VarId} {cc : CallConvId}
    {argVars : List VarId} {env : List Val} {tgt : BitVec 64}
    {spec : V4CallSpec SepProp} {Pre F : SepProp}
    (hTgt : (envGet env tgtVar).as64 = tgt)
    (hCall : ext.callsInd tgt cc spec)
    (hPre : Pre ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hPost : ∀ rets : List Val, (spec.post (envGetList env argVars) rets ∗ F) ⊢ tailPost rets) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext blkId jump post tailPost (.tailCallInd tgtVar cc argVars) env :=
  wpTerm_tailCallInd_mid (A := progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
    (hInd := by change ext.callsInd (envGet env tgtVar).as64 cc spec; rw [hTgt]; exact hCall)
    hPre hPost

private def writeStrFreshV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr strPtr : BitVec 64) (sdq : Dfrac)
    (bs : List (BitVec 8)) (pa sa : Nat) : V4CallSpec SepProp where
  cc := 2
  pre := fun args =>
    let newCap := rawVecGrowCap 0 bs.length
    ⌜(∃ x3 : BitVec 64, args = [.int .w64 selfPtr, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 x3]) ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length < 2 ^ 63 ∧
      (0 < bs.length → newCap ≤ MAX_MALLOC_REQ ∧ mallocPhysCost newCap ≤ pa ∧ mallocSlotsCost newCap ≤ sa)⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full 1#64 ∗
    ptsToU64 (selfPtr + 16#64) .full 0#64 ∗ ptsTo strPtr sdq bs ∗ m.Heap pa sa
  post := fun _ rets =>
    matchGprList 1 rets fun rs => match rs with
      | [r0] => ptsTo strPtr sdq bs ∗ ⌜r0.truncate 32 = 0#32⌝ ∗ FreshStringWritten m selfPtr bs pa sa
      | _ => ⌜False⌝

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
  have _ := And.intro href_al (And.intro href_bnd (And.intro hfmt_al hfmt_bnd))
  let vtPtr := pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_101Atom.id
  let wsAddr := pl.atomAddr stringWriteStrAtom.id
  have hcode_pad : ctx ⊢ CodeAtomLoaded padAtom pl :=
    Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)
  have hcode_ref : ctx ⊢ CodeAtomLoaded rtRefStrDispAtom pl :=
    Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)
  have hslot : ctx ⊢ ptsTo (vtPtr + 24#64) .discarded (leBytes64 wsAddr) := by
    have hro : ctx ⊢ RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_101Atom pl :=
      Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk3; sep_cancel)
    simpa [vtPtr, wsAddr, ptsToU64, AtomSep.ObjLink.LinkPlacement.targetBase] using
      Entails.trans (Entails.trans hro
        (rodata_slot_both (atom := lanon_1699e6c0cf99637dfdb5a66151c647f0_101Atom) (off := 24)
          (tgt := .atom stringWriteStrAtom.id 0)))
        (sepConj_elim_right _ _)
  have hws := string_write_str_fresh_atom_ok m selfPtr strPtr sdq bs pa sa
    hplRt hplPh hplEx hctxRt hctxPh hctxEx hm
  let wsSpec := writeStrFreshV4Spec m selfPtr strPtr sdq bs pa sa
  let stackOf : SymId → Nat := fun
    | 0 => 0
    | _ => 160 + m.mallocStackNeed
  let symAddr : SymId → BitVec 64 := fun
    | 0 => pl.resolveTarget (.sym "_RNvNtNtCs2kXltWtc1W_4core3str5count14do_count_chars" false) 0
    | 1 => pl.atomAddr padAtom.id
    | _ => pl.atomAddr rtRefStrDispAtom.id
  let ext : Arm64EnvCtx :=
    { symAddr := symAddr
      calls := fun _ _ _ => False
      callsInd := fun tgt cc sp => tgt = wsAddr ∧ cc = 2 ∧ sp = wsSpec
      callConvs := phFormatterPad_ccTable }
  let padMf : MidFn :=
    { fn := phFormatterPad_l2
      cc := 0
      abPred := FrameChunksAbLayout phFormatterPad_hints.frameSize phFormatterPad_hints.chunks }
  let refMf : MidFn :=
    { fn := rtRefStrDisp_l1
      cc := 1
      abPred := FrameChunksAbLayout 0 [] }
  let P : MidProg := MidProg.add (MidProg.add MidProg.empty 1 padMf) 2 refMf
  have hWsFn : ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit wsAddr
      (V4CallSpec.toCallSpec (CallSig.c 4 1 (160 + m.mallocStackNeed) .sysv) wsSpec) := by
    refine AtomSep.ABI.V2.fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ rb' _ => ?_) hws
    · dsimp only [V4CallSpec.toCallSpec, wsSpec, writeStrFreshV4Spec, stringWriteStrFreshSpec,
        CallSig.readArgs, CallSig.c]
      refine pure_sepConj_elim_left fun ⟨⟨x3, hargs⟩, hrest⟩ => ?_
      change [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2, Val.int .w64 rb.x3] = _ at hargs
      simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs
      exact pure_sepConj_intro_left ⟨hargs.1, hargs.2.1, hargs.2.2.1, hrest⟩ Entails.rfl
    · dsimp only [V4CallSpec.toCallSpec, wsSpec, writeStrFreshV4Spec, stringWriteStrFreshSpec,
        CallSig.readRets, CallSig.c]
      change _ ⊢ matchGprList 1 [Val.int .w64 rb'.x0] _
      exact Entails.rfl
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine ⟨fun _ _ _ _ _ _ h => False.elim h, ?_⟩
    intro sym mf cc envCtx hFn hCc _hSym hInd _hCT hEnv
    dsimp only [P, MidProg.add, MidProg.empty] at hFn
    split at hFn
    · rename_i hEq2; cases hEq2; cases hFn
      have hCcEq : cc = rtRefStrDisp_cc := by
        have : phFormatterPad_ccTable.lookup 1 = some rtRefStrDisp_cc := by decide
        rw [this] at hCc; exact Option.some.inj hCc.symm
      subst hCcEq
      have hL := arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit rtRefStrDispAtom pl ctx
        phFormatterPad_ccTable rtRefStrDisp_cc rtRefStrDisp_hints rtRefStrDisp_l1 envCtx
        (160 + m.mallocStackNeed) (fun _ => 160 + m.mallocStackNeed)
        (by decide) (fun _ h => h) hcode_ref (atomVeneers_of_ph hplPh rtRefStrDispAtom)
        rtRefStrDisp_check rtRefStrDisp_no_tpidr (fun _ _ => Nat.le_refl _)
        (fun desc c sig sp hMem hLk hSig hCall => by
          simp only [rtRefStrDisp_hints, List.mem_singleton] at hMem; subst hMem
          refine ⟨rfl, ?_⟩
          simp only [LinkPlacement.targetBase, LinkPlacement.resolveTarget]
          rw [hplEx.sym_fmt_pad, show pl.atomAddr padAtom.id + BitVec.ofInt 64 0 = ext.symAddr 1 by simp [ext, symAddr]]
          exact hEnv 1 0 c sig sp hLk hSig hCall)
        (fun _ h => nomatch h)
      have hFrame : rtRefStrDisp_hints.frameSize + (160 + m.mallocStackNeed) = stackOf 2 := by
        simp [rtRefStrDisp_hints, stackOf]
      rw [hFrame] at hL; exact hL
    · split at hFn
      · rename_i hEq1; cases hEq1; cases hFn
        have hCcEq : cc = phFormatterPad_cc := by
          have : phFormatterPad_ccTable.lookup 0 = some phFormatterPad_cc := by decide
          rw [this] at hCc; exact Option.some.inj hCc.symm
        subst hCcEq
        have hL := phFormatterPad_lowerSoundWith onExit pl ctx envCtx
          (80 + m.mallocStackNeed) (fun _ => 0) hcode_pad (atomVeneers_of_ph hplPh padAtom)
          (fun _ _ => by omega)
          (fun desc c sig sp hMem hLk hSig hCall => by
            simp only [phFormatterPad_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl
            exact ⟨rfl, hEnv 0 1 c sig sp hLk hSig hCall⟩)
          (fun desc c tgt sp hMem hLk hCall => by
            rw [hInd] at hCall; dsimp only [ext] at hCall
            rcases hCall with ⟨rfl, hcc, rfl⟩
            simp only [phFormatterPad_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl | rfl | rfl | rfl <;> try (simp at hcc)
            have hCc : c = aapcs64CallConv 4 1 0 0 false := by
              have : phFormatterPad_ccTable.lookup 2 = some (aapcs64CallConv 4 1 0 0 false) := by decide
              rw [this] at hLk; exact Option.some.inj hLk.symm
            subst hCc
            exact ⟨160 + m.mallocStackNeed, CallSig.c 4 1 (160 + m.mallocStackNeed) .sysv,
              by simp [phFormatterPad_hints]; omega, rfl, hWsFn⟩)
        have hFrame : phFormatterPad_hints.frameSize + (80 + m.mallocStackNeed) = stackOf 1 := by
          simp [phFormatterPad_hints, stackOf]; omega
        rw [hFrame] at hL; exact hL
      · cases hFn
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 2) (ccId := 1) (nArgs := 2) (nRets := 1)
    hLinked (show phFormatterPad_ccTable.lookup 1 = some (aapcs64CallConv 2 1 0 0 false) by decide)
    (Nat.le_refl _)
    (fun xs => ⌜xs = [refPtr, fmtPtr]⌝ ∗
      (ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗ ptsTo strPtr sdq bs) ∗
      ptsTo fmtPtr .full (formatterBytes selfPtr vtPtr defaultFmtFlags 0#16 0#16) ∗
      (ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full 1#64 ∗
        ptsToU64 (selfPtr + 16#64) .full 0#64 ∗ m.Heap pa sa))
    (fun _ rs =>
      (ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗ ptsTo strPtr sdq bs) ∗
      ptsTo fmtPtr .full (formatterBytes selfPtr vtPtr defaultFmtFlags 0#16 0#16) ∗
      ∃ₛ failed : Bool, ⌜(rs.headD 0#64).truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
        (⌜failed = false⌝ ∗ FreshStringWritten m selfPtr bs pa sa))
    (fun rb => by
      dsimp only [fmtOneCbArgSpec, aapcs64GprVals]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_
      exact pure_sepConj_intro_left (by simp [hx0, hx1]) Entails.rfl)
    (fun _ _ => by dsimp only [fmtOneCbArgSpec, aapcs64GprVals, List.headD]; exact Entails.rfl)
    fun xs hlen => by
      rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> try (simp at hlen)
      refine Entails.trans (AtomSep.sepConj_mono_left _ hslot) ?_
      refine Entails.trans (by sep_perm : _ ⊢ ⌜[x0, x1] = [refPtr, fmtPtr]⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun hxs => ?_
      simp only [List.cons.injEq, and_true] at hxs
      rcases hxs with ⟨rfl, rfl⟩
      rw [ptsTo_pair_u64, formatterBytes_split]
      prog_inline; intro ab _; prog_steps
      refine wpProgTerm_tailCall_bupd (A := arm64V4Arch) (lm := .erased) (AtomSep.bupd_intro _) ?_
      prog_inline; intro ab2 _; prog_steps
      prog_branch_true; prog_steps
      refine wpTerm_prog_tailCallInd_erased (spec := wsSpec)
        (F := ptsToU64 x0 rdq strPtr ∗ ptsToU64 (x0 + 8#64) rdq (BitVec.ofNat 64 bs.length) ∗
          ptsTo x1 .full (leBytes64 selfPtr) ∗ ptsTo (x1 + 8#64) .full (leBytes64 vtPtr) ∗
          ptsTo (x1 + 16#64) .full (leBytes32 defaultFmtFlags) ∗ ptsTo (x1 + 20#64) .full (leBytes16 0#16 ++ leBytes16 0#16) ∗
          ptsTo (vtPtr + 24#64) .discarded (leBytes64 wsAddr))
        rfl ⟨rfl, rfl, rfl⟩ ?_ ?_
      · dsimp only [wsSpec, writeStrFreshV4Spec, envGetList, envGet]
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full 1#64 ∗
           ptsToU64 (selfPtr + 16#64) .full 0#64 ∗ ptsTo strPtr sdq bs ∗ m.Heap pa sa) ∗ _)
          (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left
            ⟨⟨wsAddr, by simp⟩, hself_al, hself_bnd, hstr_bnd, hlen_lt, hcost⟩ Entails.rfl))
      · intro rets
        dsimp only [wsSpec, writeStrFreshV4Spec]
        refine matchGprList1_frame fun r0v => ?_
        dsimp only [List.headD]
        refine Entails.trans (by sep_perm : _ ⊢
          ((ptsToU64 x0 rdq strPtr ∗ ptsToU64 (x0 + 8#64) rdq (BitVec.ofNat 64 bs.length)) ∗ ptsTo strPtr sdq bs) ∗
          (ptsTo x1 .full (leBytes64 selfPtr) ∗ ptsTo (x1 + 8#64) .full (leBytes64 vtPtr) ∗
           ptsTo (x1 + 16#64) .full (leBytes32 defaultFmtFlags) ∗ ptsTo (x1 + 20#64) .full (leBytes16 0#16 ++ leBytes16 0#16)) ∗
          (⌜r0v.truncate 32 = 0#32⌝ ∗ FreshStringWritten m selfPtr bs pa sa) ∗
          ptsTo (vtPtr + 24#64) .discarded (leBytes64 wsAddr)) ?_
        refine Entails.trans (by sep_cancel : _ ⊢
          ((ptsToU64 x0 rdq strPtr ∗ ptsToU64 (x0 + 8#64) rdq (BitVec.ofNat 64 bs.length)) ∗ ptsTo strPtr sdq bs) ∗
          (ptsTo x1 .full (leBytes64 selfPtr) ∗ ptsTo (x1 + 8#64) .full (leBytes64 vtPtr) ∗
           ptsTo (x1 + 16#64) .full (leBytes32 defaultFmtFlags) ∗ ptsTo (x1 + 20#64) .full (leBytes16 0#16 ++ leBytes16 0#16)) ∗
          (⌜r0v.truncate 32 = 0#32⌝ ∗ FreshStringWritten m selfPtr bs pa sa)) ?_
        refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
        refine Entails.trans ?_ (sepExists_intro _ false)
        refine pure_sepConj_elim_left fun hr0 => ?_
        exact pure_sepConj_intro_left hr0 (pure_sepConj_intro_left rfl Entails.rfl)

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

#derive_abi_frames formatStringPayloadGetSpec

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
  let vtPtr := pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_101Atom.id
  have hslot_both : ctx ⊢
      ⌜(vtPtr + 24#64).toNat % 8 = 0⌝ ∗
      ptsTo (vtPtr + 24#64) .discarded (leBytes64 (pl.atomAddr stringWriteStrAtom.id)) := by
    simpa [vtPtr, ptsToU64, AtomSep.ObjLink.LinkPlacement.targetBase] using Entails.trans
      (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk3; sep_cancel))
      (rodata_slot_both (atom := lanon_1699e6c0cf99637dfdb5a66151c647f0_101Atom) (off := 24)
        (tgt := .atom stringWriteStrAtom.id 0))
  refine abiCallOk_assert_ctx_pure (Entails.trans hslot_both (AtomSep.sepConj_elim_left _ _)) fun hvt_al => ?_
  let R_out : SepProp :=
    ptsTo templatePtr tdq [0xc0#8, 0x00#8] ∗
    ptsTo fmtArgsPtr fadq (leBytes64 refPtr ++
      leBytes64 (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom.id)) ∗
    ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
    ptsTo strPtr sdq bs
  let extraP : Prop :=
    templatePtr.toNat + 2 ≤ 2 ^ 64 ∧ fmtArgsPtr.toNat % 8 = 0 ∧ fmtArgsPtr.toNat + 16 ≤ 2 ^ 64 ∧
    refPtr.toNat % 8 = 0 ∧ refPtr.toNat + 16 ≤ 2 ^ 64 ∧
    strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63 ∧
    (0 < bs.length → rawVecGrowCap 0 bs.length ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost (rawVecGrowCap 0 bs.length) ≤ pa ∧
      mallocSlotsCost (rawVecGrowCap 0 bs.length) ≤ sa)
  let R_in : SepProp := ⌜extraP⌝ ∗ R_out
  have hget := LibsignalBinary.Proofs.Runtime.PanicHook.Payload.format_string_payload_get_sym_ok
    m payPtr closurePtr argsPtr templatePtr fmtArgsPtr cdq adq R_in R_out bs pa sa (272 + m.mallocStackNeed)
    hplPh.sym_ph_21
    (Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk1; sep_cancel))
    (atomVeneers_of_ph hplPh _)
    fun selfPtr hself_al hself_bnd => by
      have hfw_raw : extraP →
          AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
            (fmtWriteOneCbSpec (160 + m.mallocStackNeed)
              (ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗ ptsTo strPtr sdq bs)
              (ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full 1#64 ∗
                ptsToU64 (selfPtr + 16#64) .full 0#64 ∗ m.Heap pa sa)
              (fun failed => ⌜failed = false⌝ ∗ FreshStringWritten m selfPtr bs pa sa)
              selfPtr vtPtr templatePtr tdq fmtArgsPtr refPtr
              (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom.id) fadq) := by
        rintro ⟨_, _, _, href_al, href_bnd, hstr_bnd, hlen_lt, hcost⟩
        exact fmt_write_one_cb_sym_ok (160 + m.mallocStackNeed)
          (ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗ ptsTo strPtr sdq bs)
          (ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full 1#64 ∗
            ptsToU64 (selfPtr + 16#64) .full 0#64 ∗ m.Heap pa sa)
          (fun failed => ⌜failed = false⌝ ∗ FreshStringWritten m selfPtr bs pa sa)
          selfPtr vtPtr (pl.atomAddr stringWriteStrAtom.id) templatePtr tdq fmtArgsPtr refPtr
          (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom.id) fadq
          hvt_al (Entails.trans hslot_both (sepConj_elim_right _ _)) hplPh hctxPh
          (fun fmtPtr hf_al hf_bnd => ref_str_display_fresh_string_ok m refPtr strPtr fmtPtr selfPtr rdq sdq
            bs pa sa href_al href_bnd hf_al hf_bnd hself_al hself_bnd hstr_bnd hlen_lt hcost
            hplRt hplPh hplEx hctxRt hctxPh hctxEx hm)
      refine AbiCallOk.conseq (by dsimp [fmtWriteOneCbSpec, LibsignalBinary.Proofs.Runtime.PanicHook.Payload.fmtWriteFreshStringSpec]; omega)
        (fun rb => by
          dsimp only [LibsignalBinary.Proofs.Runtime.PanicHook.Payload.fmtWriteFreshStringSpec,
            fmtWriteOneCbSpec, R_in, R_out]
          refine Entails.trans (by sep_perm : _ ⊢ ⌜extraP⌝ ∗ (⌜rb.x0 = selfPtr ∧ rb.x1 = vtPtr ∧
            rb.x2 = templatePtr ∧ rb.x3 = fmtArgsPtr ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗ _)) ?_
          refine pure_sepConj_elim_left fun hex => pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, _, _⟩ => ?_
          exact pure_sepConj_intro_left hex
            (pure_sepConj_intro_left ⟨hx0, hx1, hx2, hx3, hex.1, hex.2.1⟩ (by sep_perm)))
        (fun _ rb' => by
          dsimp only [LibsignalBinary.Proofs.Runtime.PanicHook.Payload.fmtWriteFreshStringSpec,
            fmtWriteOneCbSpec, R_out]
          refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ failed : Bool,
            ⌜rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
            ⌜failed = false⌝ ∗ FreshStringWritten m selfPtr bs pa sa) ∗ _) ?_
          rw [sepExists_sepConj_left]
          refine sepExists_elim fun _ => ?_
          change _ ⊢ _ ∗ FreshStringWritten m selfPtr bs pa sa
          rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
          refine pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun _ => by sep_perm)
        (abiCallOk_pull_pure hfw_raw)
  refine AbiCallOk.conseq
    (by dsimp [formatStringPayloadGetSpec, LibsignalBinary.Proofs.Runtime.PanicHook.Payload.formatStringPayloadGetSpec]; omega)
    (fun rb => by
      dsimp only [formatStringPayloadGetSpec, LibsignalBinary.Proofs.Runtime.PanicHook.Payload.formatStringPayloadGetSpec,
        R_in, R_out]
      refine pure_sepConj_elim_left fun ⟨hx0, hp1, hp2, hc1, hc2, ha1, ha2, ht, hfa1, hfa2, hr1, hr2, hs, hlen, hcost⟩ => ?_
      refine pure_sepConj_intro_left ⟨hx0, hp1, hp2, hc1, hc2, ha1, ha2⟩ ?_
      have hex : extraP := ⟨ht, hfa1, hfa2, hr1, hr2, hs, hlen, hcost⟩
      refine Entails.trans (pure_sepConj_intro_left hex Entails.rfl) (by sep_perm))
    (fun _ rb' => by
      dsimp only [formatStringPayloadGetSpec, LibsignalBinary.Proofs.Runtime.PanicHook.Payload.formatStringPayloadGetSpec, R_out]
      sep_perm)
    hget

/-- Contract for `<StaticStrPayload as PanicPayload>::get(x0 = payPtr) -> (payPtr, &str Any vtable)`. -/
@[expose] def staticStrPayloadGetSpec (pl : LinkPlacement) (payPtr : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x0 = payPtr⌝
  post := fun _ rb' =>
    ⌜rb'.x0 = payPtr ∧ rb'.x1 = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom.id⌝

/-- `AbiCallOk` for `<StaticStrPayload as PanicPayload>::get`. -/
theorem static_str_payload_get_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (payPtr : BitVec 64)
    (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom.id)
      ctx (staticStrPayloadGetSpec pl payPtr) :=
  LibsignalBinary.Proofs.Runtime.PanicHook.Payload.static_str_payload_get_atom_ok payPtr
    (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel))

end LibsignalBinary.Proofs.Cli.LinkPanicHookPayload
