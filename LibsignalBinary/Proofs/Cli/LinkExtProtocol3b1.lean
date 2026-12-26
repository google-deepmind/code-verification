/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Core
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ErrorFmt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.LinkPanicHookFmt2
import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt4a
import LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1
import GeneratedLean.SpqrAtoms
import ProofLib.Arm64.V5
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import LibsignalBinary.Proofs.Common.RflKernel
import GeneratedLean.VDec.CliV5SpqrRefU32DisplayDecomp
import GeneratedLean.VDec.CliV5SpqrRefU64DisplayDecomp
import GeneratedLean.VDec.CliV5SpqrSerErrDisplayDecomp
import GeneratedLean.VDec.CliV5SpqrPolyErrDisplayDecomp
import GeneratedLean.VDec.CliV5SpqrEncErrDisplayDecomp
import GeneratedLean.VDec.CliV5SpqrErrorFmtDecomp

/-!
# `<spqr::Error as Display>::fmt` Internal Shims & Bucket 0 (`Cli.LinkExtProtocol3b1`)

Provides shared stack/slice lemmas, bounded `Display::fmt` leaf shims (`&u32`, `&u64`,
`&serialize::Error`, `&PolynomialError`, `&EncodingError`), and Bucket-0 direct `write_str`
variants of `<spqr::Error as Display>::fmt` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtProtocol3b1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk CodeAtomLoaded Dfrac Entails MachineRegs RODataAtomLoaded Reaches
  SepPersistent SepProp affine_elim emp emp_sepConj
  length_leBytes32 length_leBytes64 pers_dup ptsTo ptsToU8 ptsToU32 ptsToU64
  ptsTo_append pure_sepConj_intro_left
  roDataAtomLoaded_bounds roDataAtomLoaded_extract_slice
  sepConj_assoc sepConj_elim_left sepConj_emp
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_sepConj_left sepExists_sepConj_right
)
open AtomSep.ObjLink (CodeAtom LinkPlacement ObjDataAtom)
open VerifiedLibraries.RustStd (defaultFmtFlags formatterBytes)
open CryptoVerification.LibsignalSpqrV1 (Error)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicHookLoadedCtx PanicHookPlacement)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrErrorBytesMatch SpqrErrorOwn reaches_pull_pure_4 spqrErrorTag
)
open LibsignalBinary.Proofs.Spqr.ErrorFmt (
  SpqrErrorFmtCodeCtx SpqrErrorFmtPlacement displayRefU32Atom displayRefU64Atom
  encErrRefFmtAtom litPolyErrPrefix polyErrRefFmtAtom serErrRefFmtAtom
  spqrErrorFmtAtom spqrErrorFmtJtAtom
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (PanicHookExtraCtx PanicHookExtraPlacement)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt2 (
  BoundedFmtVtable bfmtArgSpec bfmtDisplayU64Spec bfmtFormatterWriteStrSpec bfmtPadIntegralSpec
  bfmt_display_u64_ok bfmt_formatter_write_str_ok bfmt_pad_integral_sym_ok
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt2 (
  u32DisplayCoreSpec u32DisplayCoreSpec_frameX16 u32DisplayCoreSpec_frameX30
  u32PadCallSpec u32_display_core_ok
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt4a (fmtWriteTpl1CustomSpec bfmt_write1_ok)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1 (reaches_pure_4th)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open AtomSep (pure_sepConj_elim_left ptsToUninit ptsToUninit_add ptsTo_uninit_of_full bupd_frame_r bupd_mono)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open ProofLib.V4 (SymId Val V4CallSpec)
open ProofLib.Arm64.V4 (Arm64EnvCtx aapcs64CallConv arm64AtomBridge_abiLowerSoundTermNoTpidrWith)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked
  abiCallOk_of_wpProgCall_gpr arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr
  arm64NoTpidrWith_mono_stackNeed arm64NoTpidr_to_with arm64ProgLinked_add arm64ProgLinked_empty
  fnSpecAt_of_abiCallOk_gpr
)
open GeneratedLean.VDec.CliV5SpqrRefU32DisplayDecomp (
  cliSpqrRefU32Display_ccTable cliSpqrRefU32Display_hints cliSpqrRefU32Display_l2
  cliSpqrRefU32Display_lowerSoundWith
)
open GeneratedLean.VDec.CliV5SpqrRefU64DisplayDecomp (
  cliSpqrRefU64Display_ccTable cliSpqrRefU64Display_hints cliSpqrRefU64Display_l2
  cliSpqrRefU64Display_lowerSoundWith
)
open GeneratedLean.VDec.CliV5SpqrSerErrDisplayDecomp (
  cliSpqrSerErrDisplay_ccTable cliSpqrSerErrDisplay_hints cliSpqrSerErrDisplay_l2
  cliSpqrSerErrDisplay_lowerSoundWith
)
open GeneratedLean.VDec.CliV5SpqrPolyErrDisplayDecomp (
  cliSpqrPolyErrDisplay_ccTable cliSpqrPolyErrDisplay_hints cliSpqrPolyErrDisplay_l2
  cliSpqrPolyErrDisplay_lowerSoundWith
)
open GeneratedLean.VDec.CliV5SpqrEncErrDisplayDecomp (
  cliSpqrEncErrDisplay_atom_ok cliSpqrEncErrDisplay_cc cliSpqrEncErrDisplay_ccTable
  cliSpqrEncErrDisplay_hints cliSpqrEncErrDisplay_l1 cliSpqrEncErrDisplay_l2
)
open GeneratedLean.VDec.CliV5SpqrErrorFmtDecomp (
  cliSpqrErrorFmt_atom_ok cliSpqrErrorFmt_cc cliSpqrErrorFmt_ccTable
  cliSpqrErrorFmt_hints cliSpqrErrorFmt_l1
)
open LibsignalBinary.Generated.Spqr (
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_255Atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_256Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_257Atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_258Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_280Atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_281Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_282Atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_347Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_348Atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_349Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_350Atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_354Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_355Atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_359Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_362Atom str1_1_offa31Atom
)

attribute [local simp] bfmtDisplayU64Spec u32DisplayCoreSpec
  u32DisplayCoreSpec_frameX16 u32DisplayCoreSpec_frameX30

/-! ## 1. Context Lifting & Stack / `.rodata` / Slice Helpers -/

@[expose] def liftVt {onExit : ProcessOutcome → Prop} {ctx ctx1 : SepProp}
    (vt : BoundedFmtVtable onExit ctx) (hsub : ctx1 ⊢ ctx) : BoundedFmtVtable onExit ctx1 where
  vtablePtr := vt.vtablePtr
  writeStrFn := vt.writeStrFn
  stackNeed := vt.stackNeed
  recv := vt.recv
  hvtable_bound := vt.hvtable_bound
  hvtable_align := vt.hvtable_align
  hvtable_slot := Entails.trans hsub vt.hvtable_slot
  recv_mono := vt.recv_mono
  hwrite_str := fun dp sp dq bs rem hbs => AbiCallOk.mono_ctx hsub (vt.hwrite_str dp sp dq bs rem hbs)

theorem formatterBytes_read0 (d v : BitVec 64) (fl : BitVec 32) (w p : BitVec 16) :
    word64OfBytesLE (AtomSep.Pure.readSlice (formatterBytes d v fl w p) 0 16) 0 = d := by
  change word64OfBytesLE (leBytes64 d ++ leBytes64 v) 0 = d; simp

theorem formatterBytes_read8 (d v : BitVec 64) (fl : BitVec 32) (w p : BitVec 16) :
    word64OfBytesLE (AtomSep.Pure.readSlice (formatterBytes d v fl w p) 0 16) 8 = v := by
  change word64OfBytesLE (leBytes64 d ++ leBytes64 v) 8 = v; simp

attribute [local simp] formatterBytes_read0 formatterBytes_read8

theorem reaches_congr_pc {onExit : ProcessOutcome → Prop} {pc pc' : BitVec 64}
    {state : SepProp} {post : BitVec 64 → SepProp}
    (hpc : pc = pc') (hk : Reaches onExit pc' state post) : Reaches onExit pc state post :=
  hpc ▸ hk

theorem roData_ptsTo_full {atom : ObjDataAtom} {pl : LinkPlacement}
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) :
    RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  simpa [List.take_of_length_le (Nat.le_of_eq hlen)] using
    roDataAtomLoaded_extract_slice (atom := atom) (pl := pl) (off := 0) (len := atom.size)
      (by omega) hrel hlen

theorem reaches_with_roData {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {callerAtom : CodeAtom} {atom : ObjDataAtom} {pl : LinkPlacement}
    {ctx state : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hsplit : state ⊢ state ∗ ctx)
    (hcode : ctx ⊢ CodeAtomLoaded callerAtom pl) (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hk : let ctx' := ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes
      (ctx' ⊢ ctx) → (ctx' ⊢ CodeAtomLoaded callerAtom pl) →
      (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64 →
      Reaches onExit pc (state ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) post)
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) :
    Reaches onExit pc state post := by
  have hout : ctx ⊢
      (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
        (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
        ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono (Entails.trans hro (roDataAtomLoaded_bounds atom pl))
        (Entails.trans hro (roData_ptsTo_full hrel hlen)))
  have hpre : state ⊢
      (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
        (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
        (state ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes)) :=
    Entails.trans hsplit (Entails.trans (sepConj_mono_right state hout) (by sep_perm))
  refine Reaches.mono_pre hpre (Reaches.pure_left fun ⟨_, h48⟩ => ?_)
  have hsub : (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) ⊢ ctx :=
    sepConj_elim_left _ _
  exact hk hsub (Entails.trans hsub hcode) (by omega)

theorem reaches_pull_exists_4 {α : Sort _} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ x, Reaches onExit pc (A ∗ B ∗ C ∗ (Φ x ∗ rest)) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ((∃ₛ x, Φ x) ∗ rest)) post := by
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]
  exact Reaches.exists_left hk

theorem stack_off_toNat {sp : BitVec 64} {frame off : Nat}
    (hsp : frame ≤ sp.toNat) (hoff : off ≤ frame) (hf : frame < 2 ^ 64) :
    (sp - BitVec.ofNat 64 frame + BitVec.ofNat 64 off).toNat = sp.toNat - frame + off := by
  have hlt := sp.isLt
  have h1 : (sp - BitVec.ofNat 64 frame).toNat = sp.toNat - frame := by
    rw [BitVec.toNat_sub_of_le]
    · simp only [BitVec.toNat_ofNat]; omega
    · rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : sp.toNat - frame + off < 2 ^ 64)]

theorem stack_off_bound {sp : BitVec 64} {frame off sz : Nat} (hsp : frame ≤ sp.toNat)
    (hoff : off + sz ≤ frame := by decide) (hf : frame < 2 ^ 64 := by decide) :
    (sp - BitVec.ofNat 64 frame + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have := sp.isLt; rw [stack_off_toNat hsp (by omega) hf]; omega

theorem stack_off_align8 {sp : BitVec 64} {frame off : Nat} (hal : sp.toNat % 16 = 0)
    (hsp : frame ≤ sp.toNat) (hf8 : frame % 8 = 0 := by decide) (ho8 : off % 8 = 0 := by decide)
    (hoff : off ≤ frame := by decide) (hf : frame < 2 ^ 64 := by decide) :
    (sp - BitVec.ofNat 64 frame + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  rw [stack_off_toNat hsp hoff hf]; omega

theorem self_off_bound {ptr : BitVec 64} {off sz : Nat} (h24 : ptr.toNat + 24 ≤ 2 ^ 64)
    (hoff : off + sz ≤ 24 := by decide) (ho : off < 24 := by decide) :
    (ptr + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem x29_sub16_eq (base : BitVec 64) : base + 64#64 - 16#64 = base + 48#64 := by bv_omega

theorem list_split_extract {bs mid : List (BitVec 8)} {lo len : Nat}
    (hext : bs.extract lo (lo + len) = mid) :
    bs = bs.take lo ++ (mid ++ bs.drop (lo + len)) := by
  have hd : (bs.drop lo).take len = mid := by
    simpa [List.extract_eq_take_drop, Nat.add_sub_cancel_left] using hext
  conv_lhs => rw [← List.take_append_drop lo bs, ← List.take_append_drop len (bs.drop lo)]
  rw [hd, List.drop_drop]

theorem ptsTo_split_extract {ptr : BitVec 64} {dq : Dfrac} {bs mid : List (BitVec 8)}
    (lo len : Nat) (hlen : bs.length = 24) (hlo : lo + len ≤ 24)
    (hext : bs.extract lo (lo + len) = mid) (hmid : mid.length = len) :
    ptsTo ptr dq bs =
      (ptsTo ptr dq (bs.take lo) ∗
        (ptsTo (ptr + BitVec.ofNat 64 lo) dq mid ∗
          ptsTo (ptr + BitVec.ofNat 64 (lo + len)) dq (bs.drop (lo + len)))) := by
  have htl : (bs.take lo).length = lo := by simp [hlen]; omega
  have hdl : (bs.drop (lo + len)).length = 24 - (lo + len) := by simp [hlen]
  conv_lhs => rw [list_split_extract hext]
  rw [ptsTo_append (by rw [htl, List.length_append, hmid, hdl]; omega), htl,
    ptsTo_append (by rw [hmid, hdl]; omega), BitVec.add_assoc, hmid]
  have ha : BitVec.ofNat 64 lo + BitVec.ofNat 64 len = BitVec.ofNat 64 (lo + len) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [ha]

theorem extract1_of_getElem1 {bs : List (BitVec 8)} {sub : BitVec 8}
    (hlen : bs.length = 24) (h1 : bs[1]? = some sub) : bs.extract 1 2 = [sub] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, tl⟩⟩ <;> simp at hlen h1; subst h1; rfl

theorem extract2_concat {bs m1 m2 : List (BitVec 8)} (lo l1 l2 : Nat)
    (he1 : bs.extract lo (lo + l1) = m1) (he2 : bs.extract (lo + l1) (lo + l1 + l2) = m2) :
    bs.extract lo (lo + l1 + l2) = m1 ++ m2 := by
  rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left] at he1 he2
  rw [List.extract_eq_take_drop, show lo + l1 + l2 - lo = l1 + l2 by omega,
    List.take_add, he1, List.drop_drop, he2]

theorem ptsTo_pair32 (ptr : BitVec 64) (dq : Dfrac) (a b : BitVec 32) :
    ptsTo (ptr + 4#64) dq (leBytes32 a ++ leBytes32 b) =
      (ptsToU32 (ptr + 4#64) dq a ∗ ptsToU32 (ptr + 8#64) dq b) := by
  have hp := ptsTo_append (addr := ptr + 4#64) (dq := dq) (bs1 := leBytes32 a) (bs2 := leBytes32 b) (by simp)
  have ha : ptr + 4#64 + BitVec.ofNat 64 4 = ptr + 8#64 := by rw [BitVec.add_assoc]; rfl
  dsimp only [ptsToU32]; simpa [ha] using hp

theorem ptsTo_pair64 (ptr : BitVec 64) (dq : Dfrac) (a b : BitVec 64) :
    ptsTo (ptr + 8#64) dq (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 (ptr + 8#64) dq a ∗ ptsToU64 (ptr + 16#64) dq b) := by
  have hp := ptsTo_append (addr := ptr + 8#64) (dq := dq) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)
  have ha : ptr + 8#64 + BitVec.ofNat 64 8 = ptr + 16#64 := by rw [BitVec.add_assoc]; rfl
  dsimp only [ptsToU64]; simpa [ha] using hp

theorem reassoc_args2_stack (spBase v0 fn : BitVec 64) :
    (ptsTo (spBase + 8#64) .full (leBytes64 v0 ++ leBytes64 (spBase + 8#64)) ∗
      (ptsTo (spBase + 24#64) .full (leBytes64 fn ++ leBytes64 (spBase + 48#64)) ∗
        ptsTo (spBase + 40#64) .full (leBytes64 fn))) =
    (ptsToU64 (spBase + 8#64) .full v0 ∗ ptsTo (spBase + 16#64) .full
      (leBytes64 (spBase + 8#64) ++ leBytes64 fn ++
        (leBytes64 (spBase + 48#64) ++ leBytes64 fn))) := by
  have h1 := ptsTo_append (addr := spBase + 8#64) (dq := .full) (bs1 := leBytes64 v0)
    (bs2 := leBytes64 (spBase + 8#64)) (by simp)
  have h2 := ptsTo_append (addr := spBase + 24#64) (dq := .full)
    (bs1 := leBytes64 fn ++ leBytes64 (spBase + 48#64)) (bs2 := leBytes64 fn) (by simp)
  have h3 := ptsTo_append (addr := spBase + 16#64) (dq := .full) (bs1 := leBytes64 (spBase + 8#64))
    (bs2 := (leBytes64 fn ++ leBytes64 (spBase + 48#64)) ++ leBytes64 fn) (by simp)
  simp only [length_leBytes64, List.length_append] at h1 h2 h3
  have ha1 : spBase + 8#64 + BitVec.ofNat 64 8 = spBase + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : spBase + 24#64 + BitVec.ofNat 64 (8 + 8) = spBase + 40#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : spBase + 16#64 + BitVec.ofNat 64 8 = spBase + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha1] at h1; rw [ha2] at h2; rw [ha3] at h3
  rw [h1, ← h2, sepConj_assoc, ← h3, List.append_assoc, List.append_assoc]; rfl

theorem mk_non_param_err_own {selfPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {err : Error}
    (hself24 : selfPtr.toNat + 24 ≤ 2 ^ 64) (hm : SpqrErrorBytesMatch bs err)
    (hnp : match err with | .invalidParams _ => False | _ => True) :
    ptsTo selfPtr dq bs ⊢ SpqrErrorOwn selfPtr dq err := by
  cases err <;> try exact False.elim hnp
  all_goals
    dsimp only [SpqrErrorOwn]; simp only [sepConj_emp]
    refine Entails.trans ?_ (sepExists_intro _ bs)
    exact pure_sepConj_intro_left ⟨hself24, hm⟩ Entails.rfl

@[expose] def nonParamBucket : Error → UInt8
  | .stateDecode | .notImplemented | .msgDecode | .macVerifyFailed | .versionMismatch
  | .minimumVersion | .erroneousDataReceived | .chainNotAvailable => 0
  | .keyTrimmed _ | .keyAlreadyRequested _ | .epochOutOfRange _ | .encodingDecoding
  | .serialization => 1
  | .keyJump _ _ | .sendKeyEpochDecreased _ _ | .invalidParams _ => 2

theorem nat_max_eq (a b : Nat) : Nat.max a b = max a b := rfl

theorem bfmt_err_stk {vtStack argStack : Nat}
    (h : argStack = 32 + Nat.max 160 vtStack ∨ argStack = 80 + Nat.max 160 vtStack ∨
         argStack = 160 + vtStack ∨ argStack = vtStack) :
    112 + Nat.max argStack vtStack ≤ (448 + vtStack) - 80 := by
  rcases h with rfl | rfl | rfl | rfl <;> simp only [nat_max_eq] <;> omega

/-! ## 2. Internal `BoundedFmtVtable` Leaf Shims & Bucket-0 Variants -/

set_option hygiene false in
local macro "with_ro" ctxTerm:term:max hcode:ident hro:ident hsub:ident hcodeP:ident hroBd:ident : tactic =>
  `(tactic| refine reaches_with_roData (by sep_rw [Entails.of_eq (pers_dup $ctxTerm)]; sep_perm)
    $hcode $hro fun $hsub $hcodeP $hroBd => ?_)

private theorem resolveTarget_sym_zero (pl : LinkPlacement) (name : String) :
    pl.resolveTarget (.sym name false) 0 = pl.symAddr name := by
  simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
    AtomSep.ObjLink.LinkPlacement.targetBase]
  exact BitVec.add_zero _

private theorem resolveTarget_atom_zero (pl : LinkPlacement) (id : AtomSep.ObjLink.AtomId) :
    pl.resolveTarget (.atom id 0) 0 = pl.atomAddr id := by
  simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
    AtomSep.ObjLink.LinkPlacement.targetBase]
  bv_omega

private theorem roData_ctx_extract {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : ObjDataAtom} {P Q : SepProp}
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hk : (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64 →
      (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes ∗ P) ⊢ Q)
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) :
    (ctx ∗ P) ⊢ Q := by
  have hout : ctx ⊢
      (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
        (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
        ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono (Entails.trans hro (roDataAtomLoaded_bounds atom pl))
        (Entails.trans hro (roData_ptsTo_full hrel hlen)))
  refine Entails.trans (Q := ⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes ∗ P))
    (by
      refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
      refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ hout)) ?_
      sep_perm) ?_
  refine pure_sepConj_elim_left fun ⟨_, h48⟩ => hk (by omega)

private def refDisp_ccTable : ProofLib.V4.CallConvTable ProofLib.Arm64.V4.Arm64Loc :=
  ProofLib.Arm64.V4.arm64CallConvTableOf
    [(0, aapcs64CallConv 2 1 0 0 false), (1, aapcs64CallConv 2 1 0 0 false)]

private def refU32_hints : ProofLib.Arm64.V4.Arm64AtomHints :=
  { cliSpqrRefU32Display_hints with
    blocks := cliSpqrRefU32Display_hints.blocks.map fun b =>
      { b with entryLocs := [(ProofLib.Arm64.V4.Arm64Loc.x 1, 0), (ProofLib.Arm64.V4.Arm64Loc.x 0, 1)] } }

private def refU32_l1 : ProofLib.V4.V4Fn :=
  { cc := 0, entry := 0, allocas := [],
    blocks := [{
      params := [.int .w64, .int .w64],
      ops := [.load .w64 1],
      term := .tailCall 0 1 [0, 1]
    }] }

private theorem refU32_atom_ok :
    ProofLib.Arm64.V4.checkArm64Atom displayRefU32Atom refDisp_ccTable refU32_hints refU32_l1 = true := by
  decide +kernel

private theorem refU32_no_tpidr :
    ProofLib.Arm64.V4.checkAtomNoTpidr displayRefU32Atom refU32_hints = true := by
  decide +kernel

private def refU64_hints : ProofLib.Arm64.V4.Arm64AtomHints :=
  { cliSpqrRefU64Display_hints with
    blocks := cliSpqrRefU64Display_hints.blocks.map fun b =>
      { b with entryLocs := [(ProofLib.Arm64.V4.Arm64Loc.x 1, 0), (ProofLib.Arm64.V4.Arm64Loc.x 0, 1)] } }

private theorem refU64_atom_ok :
    ProofLib.Arm64.V4.checkArm64Atom displayRefU64Atom refDisp_ccTable refU64_hints refU32_l1 = true := by
  decide +kernel

private theorem refU64_no_tpidr :
    ProofLib.Arm64.V4.checkAtomNoTpidr displayRefU64Atom refU64_hints = true := by
  decide +kernel

theorem display_ref_u32_bfmt_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (refPtr valPtr : BitVec 64) (rdq vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (rem : Nat)
    (_href8 : refPtr.toNat + 8 ≤ 2 ^ 64) (_hval4 : valPtr.toNat + 4 ≤ 2 ^ 64)
    (hfmtAl : fmtPtr.toNat % 8 = 0) (hfmt24 : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hrem10 : 10 ≤ rem)
    (hcode : ctx ⊢ CodeAtomLoaded displayRefU32Atom pl)
    (hven : pl.veneerAt displayRefU32Atom.id 0x04 = none)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit (pl.atomAddr displayRefU32Atom.id) ctx
      (bfmtArgSpec vt (32 + Nat.max 160 vt.stackNeed) 10
        (ptsToU64 refPtr rdq valPtr ∗ ptsToU32 valPtr vdq v) refPtr fmtPtr dataPtr rem) := by
  have hf1 : defaultFmtFlags &&& 0x200000#32 = 0#32 := by decide
  have hf2 : defaultFmtFlags &&& 0x800000#32 = 0#32 := by decide
  have hcall := u32_display_core_ok valPtr vdq v fmtPtr (Nat.max 160 vt.stackNeed)
    (ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
      vt.recv dataPtr rem)
    (fun x0 =>
      ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
      ⌜x0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - 10))
    hplPh hplEx hctxPh hctxEx
    (fun digitsPtr digits _ hlen => by
      have hpad := bfmt_pad_integral_sym_ok vt fmtPtr dataPtr .full defaultFmtFlags 0#16
        digitsPtr .full digits rem (by omega) hplPh hctxPh
      refine AbiCallOk.conseq
        (spec := bfmtPadIntegralSpec vt fmtPtr dataPtr .full defaultFmtFlags 0#16
          digitsPtr .full digits rem)
        (Nat.le_refl _) (fun _ => ?_) (fun _ rb' => ?_) hpad
      · dsimp only [u32PadCallSpec, bfmtPadIntegralSpec]
        refine pure_sepConj_elim_left fun ⟨h0, h1, h3, h4, h5, hb⟩ => ?_
        exact pure_sepConj_intro_left ⟨h0, h1, h3, h4, h5, hfmtAl, hfmt24, hb, hf1, hf2⟩
          (by sep_perm)
      · dsimp only [u32PadCallSpec, bfmtPadIntegralSpec]
        refine Entails.trans (by sep_perm : _ ⊢ ptsTo digitsPtr .full digits ∗
          ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
          ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - digits.length)) ?_
        exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (vt.recv_mono dataPtr (by omega : rem - 10 ≤ rem - digits.length)))))
  have hVen : ctx ⊢ AtomVeneersLoaded displayRefU32Atom pl := by
    have hall : displayRefU32Atom.relocs.all (fun r =>
        !(r.kind == .call26 || r.kind == .jump26) || decide (r.offset = 0x04)) = true := by decide +kernel
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs fun r hr hkind => ?_)
    have h1 := List.all_eq_true.mp hall r hr
    have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
      rcases hkind with h | h <;> simp [h]
    simp only [hk, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
    rw [h1]; exact hven
  let stk := 32 + Nat.max 160 vt.stackNeed
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt"
    | _ => pl.atomAddr displayRefU32Atom.id
  let stackOf : SymId → Nat := fun _ => stk
  let u32Pre : List (BitVec 64) → SepProp := fun xs => match xs with
    | [a0, a1] =>
      ⌜a0 = valPtr ∧ a1 = fmtPtr⌝ ∗ ptsToU32 valPtr vdq v ∗
      (ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
        vt.recv dataPtr rem)
    | _ => ⌜False⌝
  let u32Post : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs => match rs with
    | [r0] =>
      ptsToU32 valPtr vdq v ∗
      (ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
        ⌜r0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - 10))
    | _ => ⌜False⌝
  let u32V4 : V4CallSpec SepProp := mkV4GprSpec 1 2 1 u32Pre u32Post
  let ext : Arm64EnvCtx := (Arm64EnvCtx.empty symAddr refDisp_ccTable).withCall 0 1 u32V4
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (hPrev := arm64ExtSound_empty symAddr refDisp_ccTable stackOf)
      (hCc := rfl) (hStack := by dsimp [stackOf, stk, u32DisplayCoreSpec]; omega)
      (hPre := fun _ => by dsimp [u32DisplayCoreSpec, u32Pre]; exact Entails.refl _)
      (hPost := fun _ _ => by dsimp [u32DisplayCoreSpec, u32Post]; exact Entails.refl _)
      (hOk := hcall)
  let P := MidProg.add MidProg.empty 1 { fn := refU32_l1, cc := 0, abPred := fun _ => True }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx _ _ _ hCalls => ?_
    have hL := arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit displayRefU32Atom pl ctx
      refDisp_ccTable (aapcs64CallConv 2 1 0 0 false) refU32_hints refU32_l1 envCtx
      stk (fun _ => stk) rfl (fun _ h => h) hcode hVen refU32_atom_ok refU32_no_tpidr
      (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig spec hmem hLk hSig hCall => by
        simp only [refU32_hints, cliSpqrRefU32Display_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        subst hmem; rw [resolveTarget_sym_zero]
        exact ⟨rfl, hCalls 0 1 calleeCc sig spec hLk hSig hCall⟩)
      (fun _ hMem => by cases hMem) (fun _ _ _ _ hMem => by cases hMem)
    exact arm64NoTpidrWith_mono_stackNeed (by change 0 + stk ≤ stk; omega) (arm64NoTpidr_to_with hL.forget)
  refine abiCallOk_of_wpProgCall_gpr (sym := 1) (ccId := 0) (nArgs := 2) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with
      | [a0, a1] =>
        ⌜a0 = refPtr ∧ a1 = fmtPtr⌝ ∗
        (ptsToU64 refPtr rdq valPtr ∗ ptsToU32 valPtr vdq v) ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
        vt.recv dataPtr rem
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] =>
        (ptsToU64 refPtr rdq valPtr ∗ ptsToU32 valPtr vdq v) ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
        ⌜r0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - 10)
      | _ => ⌜False⌝)
    (fun _ => by dsimp [bfmtArgSpec]; exact Entails.refl _)
    (fun _ _ => by dsimp [bfmtArgSpec]; exact Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
  dsimp only
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_
  subst x0 x1
  dsimp only [ptsToU64]
  prog_inline; intro ab _; dsimp only [List.map]; prog_enter
  prog_steps_block
  prog_ext_call! => r0
  dsimp only [matchGprList]
  sep_cancel

theorem display_ref_u64_bfmt_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (refPtr valPtr : BitVec 64) (rdq vdq : Dfrac) (v : BitVec 64)
    (fmtPtr dataPtr : BitVec 64) (rem : Nat)
    (_href8 : refPtr.toNat + 8 ≤ 2 ^ 64) (hval8 : valPtr.toNat + 8 ≤ 2 ^ 64)
    (hfmtAl : fmtPtr.toNat % 8 = 0) (hfmt24 : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hrem20 : 20 ≤ rem)
    (hcode : ctx ⊢ CodeAtomLoaded displayRefU64Atom pl)
    (hven : pl.veneerAt displayRefU64Atom.id 0x04 = none)
    (hplPh : PanicHookPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr displayRefU64Atom.id) ctx
      (bfmtArgSpec vt (80 + Nat.max 160 vt.stackNeed) 20
        (ptsToU64 refPtr rdq valPtr ∗ ptsToU64 valPtr vdq v) refPtr fmtPtr dataPtr rem) := by
  have hf1 : defaultFmtFlags &&& 0x200000#32 = 0#32 := by decide
  have hf2 : defaultFmtFlags &&& 0x800000#32 = 0#32 := by decide
  have hcall := bfmt_display_u64_ok vt valPtr vdq v fmtPtr dataPtr .full defaultFmtFlags 0#16
    rem hrem20 hplPh hctxPh
  have hVen : ctx ⊢ AtomVeneersLoaded displayRefU64Atom pl := by
    have hall : displayRefU64Atom.relocs.all (fun r =>
        !(r.kind == .call26 || r.kind == .jump26) || decide (r.offset = 0x04)) = true := by decide +kernel
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs fun r hr hkind => ?_)
    have h1 := List.all_eq_true.mp hall r hr
    have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
      rcases hkind with h | h <;> simp [h]
    simp only [hk, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
    rw [h1]; exact hven
  let stk := 80 + Nat.max 160 vt.stackNeed
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr "_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt"
    | _ => pl.atomAddr displayRefU64Atom.id
  let stackOf : SymId → Nat := fun _ => stk
  let u64Pre : List (BitVec 64) → SepProp := fun xs => match xs with
    | [a0, a1] =>
      ⌜a0 = valPtr ∧ a1 = fmtPtr ∧ valPtr.toNat + 8 ≤ 2 ^ 64 ∧
        fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
        defaultFmtFlags &&& 0x200000#32 = 0#32 ∧ defaultFmtFlags &&& 0x800000#32 = 0#32⌝ ∗
      ptsToU64 valPtr vdq v ∗
      ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
      vt.recv dataPtr rem
    | _ => ⌜False⌝
  let u64Post : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs => match rs with
    | [r0] =>
      ptsToU64 valPtr vdq v ∗
      ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
      ⌜r0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - 20)
    | _ => ⌜False⌝
  let u64V4 : V4CallSpec SepProp := mkV4GprSpec 1 2 1 u64Pre u64Post
  let ext : Arm64EnvCtx := (Arm64EnvCtx.empty symAddr refDisp_ccTable).withCall 0 1 u64V4
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (hPrev := arm64ExtSound_empty symAddr refDisp_ccTable stackOf)
      (hCc := rfl) (hStack := by dsimp [stackOf, stk, bfmtDisplayU64Spec]; omega)
      (hPre := fun _ => by dsimp [bfmtDisplayU64Spec, u64Pre]; exact Entails.refl _)
      (hPost := fun _ _ => by dsimp [bfmtDisplayU64Spec, u64Post]; exact Entails.refl _)
      (hOk := hcall)
  let P := MidProg.add MidProg.empty 1 { fn := refU32_l1, cc := 0, abPred := fun _ => True }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx _ _ _ hCalls => ?_
    have hL := arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit displayRefU64Atom pl ctx
      refDisp_ccTable (aapcs64CallConv 2 1 0 0 false) refU64_hints refU32_l1 envCtx
      stk (fun _ => stk) rfl (fun _ h => h) hcode hVen refU64_atom_ok refU64_no_tpidr
      (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig spec hmem hLk hSig hCall => by
        simp only [refU64_hints, cliSpqrRefU64Display_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        subst hmem; rw [resolveTarget_sym_zero]
        exact ⟨rfl, hCalls 0 1 calleeCc sig spec hLk hSig hCall⟩)
      (fun _ hMem => by cases hMem) (fun _ _ _ _ hMem => by cases hMem)
    exact arm64NoTpidrWith_mono_stackNeed (by change 0 + stk ≤ stk; omega) (arm64NoTpidr_to_with hL.forget)
  refine abiCallOk_of_wpProgCall_gpr (sym := 1) (ccId := 0) (nArgs := 2) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with
      | [a0, a1] =>
        ⌜a0 = refPtr ∧ a1 = fmtPtr⌝ ∗
        (ptsToU64 refPtr rdq valPtr ∗ ptsToU64 valPtr vdq v) ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
        vt.recv dataPtr rem
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] =>
        (ptsToU64 refPtr rdq valPtr ∗ ptsToU64 valPtr vdq v) ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
        ⌜r0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - 20)
      | _ => ⌜False⌝)
    (fun _ => by dsimp [bfmtArgSpec]; exact Entails.refl _)
    (fun _ _ => by dsimp [bfmtArgSpec]; exact Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
  dsimp only
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_
  subst x0 x1
  dsimp only [ptsToU64]
  prog_inline; intro ab _; dsimp only [List.map]; prog_enter
  prog_steps_block
  prog_ext_call! => r0
  dsimp only [matchGprList]
  sep_cancel

private def mkBfmtWsV4 {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : BoundedFmtVtable onExit ctx) (pl : LinkPlacement)
    (fmtPtr dataPtr : BitVec 64) (rem : Nat) (ro : ObjDataAtom) : V4CallSpec SepProp :=
  mkV4GprSpec 1 3 1
    (fun xs => match xs with
      | [a0, a1, a2] =>
        ⌜a0 = fmtPtr ∧ a1 = pl.atomAddr ro.id ∧ a2 = BitVec.ofNat 64 ro.bytes.length ∧
          fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
          (pl.atomAddr ro.id).toNat + ro.bytes.length ≤ 2 ^ 64⌝ ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
        ptsTo (pl.atomAddr ro.id) .discarded ro.bytes ∗ vt.recv dataPtr rem
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] =>
        ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
        ptsTo (pl.atomAddr ro.id) .discarded ro.bytes ∗
        ⌜r0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - ro.bytes.length)
      | _ => ⌜False⌝)

theorem serialize_error_ref_fmt_bfmt_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (refPtr valPtr : BitVec 64) (rdq vdq : Dfrac) (sub : BitVec 8)
    (fmtPtr dataPtr : BitVec 64) (rem : Nat)
    (_href8 : refPtr.toNat + 8 ≤ 2 ^ 64) (_hval1 : valPtr.toNat + 1 ≤ 2 ^ 64)
    (hfmtAl : fmtPtr.toNat % 8 = 0) (hfmt24 : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hrem40 : 40 ≤ rem)
    (hpl : SpqrErrorFmtPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctx : ctx ⊢ SpqrErrorFmtCodeCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit (pl.atomAddr serErrRefFmtAtom.id) ctx
      (bfmtArgSpec vt vt.stackNeed 40 (ptsToU64 refPtr rdq valPtr ∗ ptsToU8 valPtr vdq sub)
        refPtr fmtPtr dataPtr rem) := by
  have hcode : ctx ⊢ CodeAtomLoaded serErrRefFmtAtom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hro257 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_257Atom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hro258 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_258Atom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hVen : ctx ⊢ AtomVeneersLoaded serErrRefFmtAtom pl := by
    have hall : serErrRefFmtAtom.relocs.all (fun r =>
        !(r.kind == .call26 || r.kind == .jump26) ||
        decide (r.offset = 0x20 ∨ r.offset = 0x30)) = true := by decide +kernel
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs fun r hr hkind => ?_)
    have h1 := List.all_eq_true.mp hall r hr
    have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
      rcases hkind with h | h <;> simp [h]
    simp only [hk, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
    rcases h1 with h | h <;> rw [h]
    · exact hpl.ven_ser_20
    · exact hpl.ven_ser_30
  let symAddr : SymId → BitVec 64
    | 0 => pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_258Atom.id
    | 1 => pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_str"
    | 2 => pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_257Atom.id
    | _ => pl.atomAddr serErrRefFmtAtom.id
  let stackOf : SymId → Nat := fun _ => vt.stackNeed
  let ext : Arm64EnvCtx :=
    { symAddr := symAddr
      calls := fun s cc sp => s = 1 ∧ cc = 1 ∧
        ∃ ro : ObjDataAtom, ro.bytes.length ≤ 40 ∧ sp = mkBfmtWsV4 vt pl fmtPtr dataPtr rem ro
      callsInd := fun _ _ _ => False
      callConvs := cliSpqrSerErrDisplay_ccTable }
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId cc sig sp hCall hLk hSig
    rcases hCall with ⟨rfl, rfl, ro, hlen, rfl⟩
    have hcc : cc = aapcs64CallConv 3 1 0 0 false := Option.some.inj hLk.symm; subst hcc
    have hsig : sig = AtomSep.ABI.V2.CallSig.c 3 1 vt.stackNeed .sysv := Option.some.inj hSig.symm; subst hsig
    exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
      (fun _ => by dsimp [bfmtFormatterWriteStrSpec, mkBfmtWsV4]; exact Entails.refl _)
      (fun _ _ => by dsimp [bfmtFormatterWriteStrSpec, mkBfmtWsV4]; exact Entails.refl _)
      (bfmt_formatter_write_str_ok vt fmtPtr dataPtr .full defaultFmtFlags 0#16 0#16
        (pl.atomAddr ro.id) .discarded ro.bytes rem (by omega) hplEx hctxEx)
  let P := MidProg.add MidProg.empty 3 { fn := cliSpqrSerErrDisplay_l2, cc := 0, abPred := fun _ => True }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx hSym _ _ hCalls => ?_
    have hL := cliSpqrSerErrDisplay_lowerSoundWith onExit pl ctx envCtx vt.stackNeed (fun _ => vt.stackNeed)
      hcode hVen (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig spec hmem hLk hSig hCall => by
        simp only [cliSpqrSerErrDisplay_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        subst hmem; rw [resolveTarget_sym_zero]
        exact ⟨rfl, hCalls 1 1 calleeCc sig spec hLk hSig hCall⟩)
      (fun desc hmem => by
        simp only [cliSpqrSerErrDisplay_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> (rw [hSym]; dsimp [ext, symAddr]; rw [resolveTarget_atom_zero]; bv_solve))
    exact arm64NoTpidrWith_mono_stackNeed (by change 0 + vt.stackNeed ≤ vt.stackNeed; omega)
      (arm64NoTpidr_to_with hL.forget)
  refine abiCallOk_of_wpProgCall_gpr (sym := 3) (ccId := 0) (nArgs := 2) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with
      | [a0, a1] =>
        ⌜a0 = refPtr ∧ a1 = fmtPtr⌝ ∗
        (ptsToU64 refPtr rdq valPtr ∗ ptsToU8 valPtr vdq sub) ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
        vt.recv dataPtr rem
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] =>
        (ptsToU64 refPtr rdq valPtr ∗ ptsToU8 valPtr vdq sub) ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
        ⌜r0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - 40)
      | _ => ⌜False⌝)
    (fun _ => by dsimp [bfmtArgSpec]; exact Entails.refl _)
    (fun _ _ => by dsimp [bfmtArgSpec]; exact Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
  dsimp only
  refine roData_ctx_extract hro257 fun h257Bd => ?_
  refine roData_ctx_extract hro258 fun h258Bd => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜x0 = refPtr ∧ x1 = fmtPtr⌝ ∗
    (ptsTo (pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_257Atom.id) .discarded
      lanon_ee2a7c9dd87421076c4efda6f1cccc03_257Atom.bytes ∗
     ptsTo (pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_258Atom.id) .discarded
      lanon_ee2a7c9dd87421076c4efda6f1cccc03_258Atom.bytes ∗
     ptsToU64 refPtr rdq valPtr ∗ ptsToU8 valPtr vdq sub ∗
     ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
     vt.recv dataPtr rem)) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_
  subst x0 x1
  dsimp only [ptsToU64, ptsToU8]
  prog_inline; intro ab _; dsimp only [List.map]; prog_enter
  prog_steps_block
  by_cases hsub : sub = 1#8
  · subst hsub
    prog_branch_false by decide
    prog_steps_block
    have hC : ext.calls 1 1 (mkBfmtWsV4 vt pl fmtPtr dataPtr rem
        lanon_ee2a7c9dd87421076c4efda6f1cccc03_258Atom) :=
      ⟨rfl, rfl, lanon_ee2a7c9dd87421076c4efda6f1cccc03_258Atom, by decide, rfl⟩
    prog_ext_call! hC => r0
    dsimp only [matchGprList]
    have hle : lanon_ee2a7c9dd87421076c4efda6f1cccc03_258Atom.bytes.length ≤ 40 := by decide
    have hmono := vt.recv_mono dataPtr (r1 := rem - 40)
      (r2 := rem - lanon_ee2a7c9dd87421076c4efda6f1cccc03_258Atom.bytes.length) (by omega)
    sep_rw [hmono]; sep_cancel
  · have hnz : sub.toNat ≠ 1 := fun h => hsub (BitVec.eq_of_toNat_eq h)
    prog_branch_true by simp; intro h; apply hnz; bv_omega
    prog_steps_block
    have hC : ext.calls 1 1 (mkBfmtWsV4 vt pl fmtPtr dataPtr rem
        lanon_ee2a7c9dd87421076c4efda6f1cccc03_257Atom) :=
      ⟨rfl, rfl, lanon_ee2a7c9dd87421076c4efda6f1cccc03_257Atom, by decide, rfl⟩
    prog_ext_call! hC => r0
    dsimp only [matchGprList]
    have hle : lanon_ee2a7c9dd87421076c4efda6f1cccc03_257Atom.bytes.length ≤ 40 := by decide
    have hmono := vt.recv_mono dataPtr (r1 := rem - 40)
      (r2 := rem - lanon_ee2a7c9dd87421076c4efda6f1cccc03_257Atom.bytes.length) (by omega)
    sep_rw [hmono]; sep_cancel

theorem poly_error_ref_fmt_bfmt_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (refPtr valPtr : BitVec 64) (rdq vdq : Dfrac) (sub : BitVec 8)
    (fmtPtr dataPtr : BitVec 64) (rem : Nat)
    (_href8 : refPtr.toNat + 8 ≤ 2 ^ 64) (_hval1 : valPtr.toNat + 1 ≤ 2 ^ 64)
    (hfmtAl : fmtPtr.toNat % 8 = 0) (hfmt24 : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hrem37 : 37 ≤ rem)
    (hpl : SpqrErrorFmtPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctx : ctx ⊢ SpqrErrorFmtCodeCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit (pl.atomAddr polyErrRefFmtAtom.id) ctx
      (bfmtArgSpec vt vt.stackNeed 37 (ptsToU64 refPtr rdq valPtr ∗ ptsToU8 valPtr vdq sub)
        refPtr fmtPtr dataPtr rem) := by
  have hcode : ctx ⊢ CodeAtomLoaded polyErrRefFmtAtom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hro280 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_280Atom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hro281 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_281Atom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hro282 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_282Atom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hVen : ctx ⊢ AtomVeneersLoaded polyErrRefFmtAtom pl := by
    have hall : polyErrRefFmtAtom.relocs.all (fun r =>
        !(r.kind == .call26 || r.kind == .jump26) ||
        decide (r.offset = 0x24 ∨ r.offset = 0x34 ∨ r.offset = 0x44)) = true := by decide +kernel
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs fun r hr hkind => ?_)
    have h1 := List.all_eq_true.mp hall r hr
    have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
      rcases hkind with h | h <;> simp [h]
    simp only [hk, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
    rcases h1 with h | h | h <;> rw [h]
    · exact hpl.ven_poly_24
    · exact hpl.ven_poly_34
    · exact hpl.ven_poly_44
  let symAddr : SymId → BitVec 64
    | 0 => pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_281Atom.id
    | 1 => pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_str"
    | 2 => pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_280Atom.id
    | 3 => pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_282Atom.id
    | _ => pl.atomAddr polyErrRefFmtAtom.id
  let stackOf : SymId → Nat := fun _ => vt.stackNeed
  let ext : Arm64EnvCtx :=
    { symAddr := symAddr
      calls := fun s cc sp => s = 1 ∧ cc = 1 ∧
        ∃ ro : ObjDataAtom, ro.bytes.length ≤ 37 ∧ sp = mkBfmtWsV4 vt pl fmtPtr dataPtr rem ro
      callsInd := fun _ _ _ => False
      callConvs := cliSpqrPolyErrDisplay_ccTable }
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId cc sig sp hCall hLk hSig
    rcases hCall with ⟨rfl, rfl, ro, hlen, rfl⟩
    have hcc : cc = aapcs64CallConv 3 1 0 0 false := Option.some.inj hLk.symm; subst hcc
    have hsig : sig = AtomSep.ABI.V2.CallSig.c 3 1 vt.stackNeed .sysv := Option.some.inj hSig.symm; subst hsig
    exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
      (fun _ => by dsimp [bfmtFormatterWriteStrSpec, mkBfmtWsV4]; exact Entails.refl _)
      (fun _ _ => by dsimp [bfmtFormatterWriteStrSpec, mkBfmtWsV4]; exact Entails.refl _)
      (bfmt_formatter_write_str_ok vt fmtPtr dataPtr .full defaultFmtFlags 0#16 0#16
        (pl.atomAddr ro.id) .discarded ro.bytes rem (by omega) hplEx hctxEx)
  let P := MidProg.add MidProg.empty 4 { fn := cliSpqrPolyErrDisplay_l2, cc := 0, abPred := fun _ => True }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx hSym _ _ hCalls => ?_
    have hL := cliSpqrPolyErrDisplay_lowerSoundWith onExit pl ctx envCtx vt.stackNeed (fun _ => vt.stackNeed)
      hcode hVen (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig spec hmem hLk hSig hCall => by
        simp only [cliSpqrPolyErrDisplay_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        subst hmem; rw [resolveTarget_sym_zero]
        exact ⟨rfl, hCalls 1 1 calleeCc sig spec hLk hSig hCall⟩)
      (fun desc hmem => by
        simp only [cliSpqrPolyErrDisplay_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl <;> (rw [hSym]; dsimp [ext, symAddr]; rw [resolveTarget_atom_zero]; bv_solve))
    exact arm64NoTpidrWith_mono_stackNeed (by change 0 + vt.stackNeed ≤ vt.stackNeed; omega)
      (arm64NoTpidr_to_with hL.forget)
  refine abiCallOk_of_wpProgCall_gpr (sym := 4) (ccId := 0) (nArgs := 2) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with
      | [a0, a1] =>
        ⌜a0 = refPtr ∧ a1 = fmtPtr⌝ ∗
        (ptsToU64 refPtr rdq valPtr ∗ ptsToU8 valPtr vdq sub) ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
        vt.recv dataPtr rem
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] =>
        (ptsToU64 refPtr rdq valPtr ∗ ptsToU8 valPtr vdq sub) ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
        ⌜r0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - 37)
      | _ => ⌜False⌝)
    (fun _ => by dsimp [bfmtArgSpec]; exact Entails.refl _)
    (fun _ _ => by dsimp [bfmtArgSpec]; exact Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
  dsimp only
  refine roData_ctx_extract hro280 fun h280Bd => ?_
  refine roData_ctx_extract hro281 fun h281Bd => ?_
  refine roData_ctx_extract hro282 fun h282Bd => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜x0 = refPtr ∧ x1 = fmtPtr⌝ ∗
    (ptsTo (pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_280Atom.id) .discarded
      lanon_ee2a7c9dd87421076c4efda6f1cccc03_280Atom.bytes ∗
     ptsTo (pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_281Atom.id) .discarded
      lanon_ee2a7c9dd87421076c4efda6f1cccc03_281Atom.bytes ∗
     ptsTo (pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_282Atom.id) .discarded
      lanon_ee2a7c9dd87421076c4efda6f1cccc03_282Atom.bytes ∗
     ptsToU64 refPtr rdq valPtr ∗ ptsToU8 valPtr vdq sub ∗
     ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
     vt.recv dataPtr rem)) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_
  subst x0 x1
  dsimp only [ptsToU64, ptsToU8]
  prog_inline; intro ab _; dsimp only [List.map]; prog_enter
  prog_steps_block
  by_cases hsub0 : sub = 0#8
  · subst hsub0
    prog_branch_true by decide
    prog_steps_block
    have hC : ext.calls 1 1 (mkBfmtWsV4 vt pl fmtPtr dataPtr rem
        lanon_ee2a7c9dd87421076c4efda6f1cccc03_280Atom) :=
      ⟨rfl, rfl, lanon_ee2a7c9dd87421076c4efda6f1cccc03_280Atom, by decide, rfl⟩
    prog_ext_call! hC => r0
    dsimp only [matchGprList]
    have hle : lanon_ee2a7c9dd87421076c4efda6f1cccc03_280Atom.bytes.length ≤ 37 := by decide
    have hmono := vt.recv_mono dataPtr (r1 := rem - 37)
      (r2 := rem - lanon_ee2a7c9dd87421076c4efda6f1cccc03_280Atom.bytes.length) (by omega)
    sep_rw [hmono]; sep_cancel
  · have hnz0 : sub.toNat ≠ 0 := fun h => hsub0 (BitVec.eq_of_toNat_eq h)
    prog_branch_false by simp; intro h; apply hnz0; bv_omega
    prog_steps_block
    by_cases hsub1 : sub = 1#8
    · subst hsub1
      prog_branch_false by decide
      prog_steps_block
      have hC : ext.calls 1 1 (mkBfmtWsV4 vt pl fmtPtr dataPtr rem
          lanon_ee2a7c9dd87421076c4efda6f1cccc03_281Atom) :=
        ⟨rfl, rfl, lanon_ee2a7c9dd87421076c4efda6f1cccc03_281Atom, by decide, rfl⟩
      prog_ext_call! hC => r0
      dsimp only [matchGprList]
      have hle : lanon_ee2a7c9dd87421076c4efda6f1cccc03_281Atom.bytes.length ≤ 37 := by decide
      have hmono := vt.recv_mono dataPtr (r1 := rem - 37)
        (r2 := rem - lanon_ee2a7c9dd87421076c4efda6f1cccc03_281Atom.bytes.length) (by omega)
      sep_rw [hmono]; sep_cancel
    · have hnz1 : sub.toNat ≠ 1 := fun h => hsub1 (BitVec.eq_of_toNat_eq h)
      prog_branch_true by simp; intro h; apply hnz1; bv_omega
      prog_steps_block
      have hC : ext.calls 1 1 (mkBfmtWsV4 vt pl fmtPtr dataPtr rem
          lanon_ee2a7c9dd87421076c4efda6f1cccc03_282Atom) :=
        ⟨rfl, rfl, lanon_ee2a7c9dd87421076c4efda6f1cccc03_282Atom, by decide, rfl⟩
      prog_ext_call! hC => r0
      dsimp only [matchGprList]
      have hle : lanon_ee2a7c9dd87421076c4efda6f1cccc03_282Atom.bytes.length ≤ 37 := by decide
      have hmono := vt.recv_mono dataPtr (r1 := rem - 37)
        (r2 := rem - lanon_ee2a7c9dd87421076c4efda6f1cccc03_282Atom.bytes.length) (by omega)
      sep_rw [hmono]; sep_cancel

theorem encoding_error_ref_fmt_bfmt_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (refPtr valPtr : BitVec 64) (rdq vdq : Dfrac) (sub : BitVec 8)
    (fmtPtr dataPtr : BitVec 64) (rem : Nat)
    (_href8 : refPtr.toNat + 8 ≤ 2 ^ 64) (hval1 : valPtr.toNat + 1 ≤ 2 ^ 64)
    (hfmtAl : fmtPtr.toNat % 8 = 0) (hfmt24 : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hrem55 : 55 ≤ rem)
    (hpl : SpqrErrorFmtPlacement pl) (hplPh : PanicHookPlacement pl)
    (hplEx : PanicHookExtraPlacement pl)
    (hctx : ctx ⊢ SpqrErrorFmtCodeCtx pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit (pl.atomAddr encErrRefFmtAtom.id) ctx
      (bfmtArgSpec vt (160 + vt.stackNeed) 55
        (ptsToU64 refPtr rdq valPtr ∗ ptsToU8 valPtr vdq sub) refPtr fmtPtr dataPtr rem) := by
  have hcode : ctx ⊢ CodeAtomLoaded encErrRefFmtAtom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hro255 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_255Atom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hro256 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_256Atom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hroa31 : ctx ⊢ RODataAtomLoaded str1_1_offa31Atom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hVen : ctx ⊢ AtomVeneersLoaded encErrRefFmtAtom pl := by
    have hall : encErrRefFmtAtom.relocs.all (fun r =>
        !(r.kind == .call26 || r.kind == .jump26) ||
        decide (r.offset = 0x34 ∨ r.offset = 0x68 ∨ r.offset = 0x8c)) = true := by decide +kernel
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs fun r hr hkind => ?_)
    have h1 := List.all_eq_true.mp hall r hr
    have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
      rcases hkind with h | h <;> simp [h]
    simp only [hk, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
    rcases h1 with h | h | h <;> rw [h]
    · exact hpl.ven_enc_34
    · exact hpl.ven_enc_68
    · exact hpl.ven_enc_8c
  let fwStack := 112 + vt.stackNeed
  let mkWsTailV4 (ab : ProofLib.V4.AllocaId → BitVec 64) (ro : ObjDataAtom) : V4CallSpec SepProp :=
    let base := mkBfmtWsV4 vt pl fmtPtr dataPtr rem ro
    { base with pre := fun args => ProofLib.Arm64.V4.allocaRes cliSpqrEncErrDisplay_l1.allocas ab ∗ base.pre args }
  let mkFwV4 (slotRef argsPtr : BitVec 64) : V4CallSpec SepProp :=
    mkV4GprSpec 2 4 1
      (fun xs => match xs with
        | [a0, a1, a2, a3] =>
          ⌜a0 = dataPtr ∧ a1 = vt.vtablePtr ∧ a2 = pl.atomAddr str1_1_offa31Atom.id ∧
            a3 = argsPtr ∧ 1 ≤ litPolyErrPrefix.length ∧ litPolyErrPrefix.length < 128 ∧
            argsPtr.toNat % 8 = 0 ∧ slotRef.toNat + 8 ≤ 2 ^ 64⌝ ∗
          ptsTo argsPtr .full (leBytes64 slotRef ++ leBytes64 (pl.atomAddr polyErrRefFmtAtom.id)) ∗
          (ptsToU64 slotRef .full valPtr ∗ ptsToU8 valPtr vdq sub) ∗ vt.recv dataPtr rem
        | _ => ⌜False⌝)
      (fun _ rs => match rs with
        | [r0] =>
          ptsTo argsPtr .full (leBytes64 slotRef ++ leBytes64 (pl.atomAddr polyErrRefFmtAtom.id)) ∗
          (ptsToU64 slotRef .full valPtr ∗ ptsToU8 valPtr vdq sub) ∗
          ⌜r0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - (litPolyErrPrefix.length + 37))
        | _ => ⌜False⌝)
  let symAddr : SymId → BitVec 64
    | 0 => pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_255Atom.id
    | 1 => pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_str"
    | 2 => pl.atomAddr polyErrRefFmtAtom.id
    | 3 => pl.atomAddr str1_1_offa31Atom.id
    | 4 => pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write"
    | 5 => pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_256Atom.id
    | _ => pl.atomAddr encErrRefFmtAtom.id
  let envCtx (ab : ProofLib.V4.AllocaId → BitVec 64) : Arm64EnvCtx :=
    { symAddr := symAddr
      calls := fun s cc sp =>
        (s = 1 ∧ cc = 1 ∧ ∃ ro : ObjDataAtom, ro.bytes.length ≤ 55 ∧
          sp = mkWsTailV4 ab ro) ∨
        (s = 4 ∧ cc = 2 ∧ ∃ (slotRef argsPtr : BitVec 64),
          slotRef.toNat + 8 ≤ 2 ^ 64 ∧ sp = mkFwV4 slotRef argsPtr)
      callsInd := fun _ _ _ => False
      callConvs := cliSpqrEncErrDisplay_ccTable }
  have hLower := ProofLib.Arm64.V4.arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailAlloca onExit
    encErrRefFmtAtom pl ctx cliSpqrEncErrDisplay_ccTable cliSpqrEncErrDisplay_cc
    cliSpqrEncErrDisplay_hints cliSpqrEncErrDisplay_l1 envCtx fwStack
    (fun d => if d.sym == 1 then vt.stackNeed else fwStack)
    (fun d => d.stackNeed)
    rfl (fun _ h => h) (by rfl) hcode hVen cliSpqrEncErrDisplay_atom_ok
    (fun d hd _ => by
      simp only [cliSpqrEncErrDisplay_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> dsimp [fwStack] <;> omega)
    (fun d hd _ => by
      simp only [cliSpqrEncErrDisplay_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> dsimp [fwStack] <;> omega)
    (by intro _ h; cases h)
    (fun ab desc calleeCc sig spec _ hHasCall hmem hLk hSig hCall => by
      simp only [cliSpqrEncErrDisplay_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exfalso
        rcases hHasCall with ⟨b, hb, argVars, hop⟩
        simp only [cliSpqrEncErrDisplay_l1, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl <;> simp at hop
      · rcases hCall with ⟨h1, _⟩ | ⟨_, _, slotRef, argsPtr, hslotBd, rfl⟩
        · cases h1
        · have hcc : calleeCc = aapcs64CallConv 4 1 0 0 false := Option.some.inj hLk.symm; subst hcc
          dsimp only at hSig
          rw [show (4 == 1) = false from rfl] at hSig
          simp only [Bool.false_eq_true, ↓reduceIte] at hSig
          rw [ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 4 1 fwStack .sysv (by decide) (by decide)] at hSig
          injection hSig with hsig; subst hsig
          refine ⟨rfl, ?_⟩
          rw [resolveTarget_sym_zero]
          have hfw := bfmt_write1_ok vt vt.stackNeed 37
            (ptsToU64 slotRef .full valPtr ∗ ptsToU8 valPtr vdq sub)
            str1_1_offa31Atom litPolyErrPrefix dataPtr argsPtr slotRef
            (pl.atomAddr polyErrRefFmtAtom.id) .full rem
            (by change 18 + 37 ≤ rem; omega) rfl rfl (by decide) hroa31 hplPh hctxPh
            (fun fmtPtr0 hfAl hfBd => poly_error_ref_fmt_bfmt_ok vt slotRef valPtr
              .full vdq sub fmtPtr0 dataPtr (rem - litPolyErrPrefix.length) hslotBd hval1 hfAl hfBd
              (by change 37 ≤ rem - 18; omega) hpl hplEx hctx hctxEx)
          exact fnSpecAt_of_abiCallOk_gpr
            (by dsimp [fmtWriteTpl1CustomSpec, fwStack]; simp only [nat_max_eq]; omega)
            (fun _ => by
              dsimp [fmtWriteTpl1CustomSpec, mkFwV4]
              refine pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, hl1, hl2, hal, _⟩ =>
                pure_sepConj_intro_left ⟨h0, h1, h2, h3, hl1, hl2, hal⟩ Entails.rfl)
            (fun _ _ => by dsimp [fmtWriteTpl1CustomSpec, mkFwV4]; exact Entails.refl _)
            hfw)
    (fun ab desc calleeCc sig spec _ hHasTail hmem hLk hSig hCall => by
      simp only [cliSpqrEncErrDisplay_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · rcases hCall with ⟨_, _, ro, hlen, rfl⟩ | ⟨h4, _⟩
        · have hcc : calleeCc = aapcs64CallConv 3 1 0 0 false := Option.some.inj hLk.symm; subst hcc
          dsimp only at hSig
          simp only [beq_self_eq_true, ↓reduceIte] at hSig
          rw [ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 3 1 vt.stackNeed .sysv (by decide) (by decide)] at hSig
          injection hSig with hsig; subst hsig
          refine ⟨mkBfmtWsV4 vt pl fmtPtr dataPtr rem ro,
            fun _ => AtomSep.bupd_intro _, fun _ _ => Entails.rfl, rfl, ?_⟩
          rw [resolveTarget_sym_zero]
          exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
            (fun _ => by dsimp [bfmtFormatterWriteStrSpec, mkBfmtWsV4]; exact Entails.refl _)
            (fun _ _ => by dsimp [bfmtFormatterWriteStrSpec, mkBfmtWsV4]; exact Entails.refl _)
            (bfmt_formatter_write_str_ok vt fmtPtr dataPtr .full defaultFmtFlags 0#16 0#16
              (pl.atomAddr ro.id) .discarded ro.bytes rem (by omega) hplEx hctxEx)
        · cases h4
      · exfalso
        rcases hHasTail with ⟨b, hb, argVars, ht⟩
        simp only [cliSpqrEncErrDisplay_l1, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl <;> cases ht)
    (hSyms := fun _ desc _ hmem => by
      simp only [cliSpqrEncErrDisplay_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;>
        (dsimp [envCtx, symAddr]; rw [resolveTarget_atom_zero]; bv_solve))
  let topSpec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args =>
        ⌜args = [.int .w64 refPtr, .int .w64 fmtPtr] ∧
          (pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_255Atom.id).toNat +
            lanon_ee2a7c9dd87421076c4efda6f1cccc03_255Atom.bytes.length ≤ 2 ^ 64 ∧
          (pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_256Atom.id).toNat +
            lanon_ee2a7c9dd87421076c4efda6f1cccc03_256Atom.bytes.length ≤ 2 ^ 64⌝ ∗
        (ptsToU64 refPtr rdq valPtr ∗ ptsToU8 valPtr vdq sub) ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
        vt.recv dataPtr rem ∗
        ptsTo (pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_255Atom.id) .discarded
          lanon_ee2a7c9dd87421076c4efda6f1cccc03_255Atom.bytes ∗
        ptsTo (pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_256Atom.id) .discarded
          lanon_ee2a7c9dd87421076c4efda6f1cccc03_256Atom.bytes
      post := fun _ rets =>
        (ptsToU64 refPtr rdq valPtr ∗ ptsToU8 valPtr vdq sub) ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
        ∃ₛ r0 : BitVec 64, ⌜rets = [.int .w64 r0] ∧ r0.truncate 32 = 0#32⌝ ∗
        vt.recv dataPtr (rem - 55) }
  have hAbi := ProofLib.Arm64.V4.abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAlloca
    (spec := topSpec) hLower fun args ab hLay => by
    dsimp only [topSpec]
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hArgs, h255Bd, h256Bd⟩ => ?_
    subst hArgs
    dsimp only [ptsToU64, ptsToU8]
    wp_erased_enter
    wp_erased_steps
    by_cases hsub2 : sub.toNat ≤ 2
    · have hcond : ((2#32).ule (BitVec.truncate 32 (BitVec.zeroExtend 64 sub)) &&
          !BitVec.truncate 32 (BitVec.zeroExtend 64 sub) - 2#32 == 0#32) = false := by
        rcases (show sub = 0#8 ∨ sub = 1#8 ∨ sub = 2#8 by
          rcases (show sub.toNat = 0 ∨ sub.toNat = 1 ∨ sub.toNat = 2 by omega) with h | h | h
          · exact Or.inl (BitVec.eq_of_toNat_eq h)
          · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
          · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq h))) with rfl | rfl | rfl <;> decide
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      have hfmtSplit : ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) =
          (ptsTo fmtPtr .full (leBytes64 dataPtr) ∗
            ptsTo (fmtPtr + 8#64) .full (leBytes64 vt.vtablePtr) ∗
            ptsTo (fmtPtr + 16#64) .full (leBytes32 defaultFmtFlags ++ (leBytes16 0#16 ++ leBytes16 0#16))) := by
        dsimp only [formatterBytes]
        have h1 : (leBytes64 dataPtr).length = 8 := rfl
        have h2 : (leBytes64 vt.vtablePtr).length = 8 := rfl
        have h3 : (leBytes32 defaultFmtFlags ++ (leBytes16 0#16 ++ leBytes16 0#16)).length = 8 := rfl
        rw [ptsTo_append (by simp [h1, h2, h3]), h1, ptsTo_append (by simp [h2, h3]), h2]
        have ha1 : (fmtPtr + 8#64) + 8#64 = fmtPtr + 16#64 := by bv_omega
        rw [ha1]
      have halloc : ProofLib.Arm64.V4.allocaRes cliSpqrEncErrDisplay_l1.allocas ab =
          (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗ emp) := rfl
      have hAbAl16 : (ab 0).toNat % 16 = 0 := by
        rcases hLay with ⟨sp0, hsp0Al, rfl⟩
        change (sp0 + (-48#64)).toNat % 16 = 0
        bv_omega
      rw [halloc, sepConj_emp, hfmtSplit]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun hab32 => ?_
      have hsplit32 : ptsToUninit (ab 0) 32 =
          (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
            ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8) := by
        have h1 := ptsToUninit_add (addr := ab 0) (m := 8) (n := 24) (by decide)
        have h2 := ptsToUninit_add (addr := ab 0 + 8#64) (m := 8) (n := 16) (by decide)
        have h3 := ptsToUninit_add (addr := ab 0 + 16#64) (m := 8) (n := 8) (by decide)
        have ha1 : (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 := by bv_omega
        have ha2 : (ab 0 + 16#64) + 8#64 = ab 0 + 24#64 := by bv_omega
        rw [h1, h2, ha1, h3, ha2]
      rw [hsplit32]
      wp_erased_steps
      have hargsPair : (ptsTo (ab 0 + 16#64) .full (leBytes64 (ab 0 + 8#64)) ∗
          ptsTo (ab 0 + 24#64) .full (leBytes64 (pl.atomAddr polyErrRefFmtAtom.id))) =
          ptsTo (ab 0 + 16#64) .full
            (leBytes64 (ab 0 + 8#64) ++ leBytes64 (pl.atomAddr polyErrRefFmtAtom.id)) := by
        have hp := ptsTo_append (addr := ab 0 + 16#64) (dq := .full)
          (bs1 := leBytes64 (ab 0 + 8#64)) (bs2 := leBytes64 (pl.atomAddr polyErrRefFmtAtom.id))
          (by simp)
        have ha : (ab 0 + 16#64) + BitVec.ofNat 64 8 = ab 0 + 24#64 := by bv_omega
        simpa [length_leBytes64, ha] using hp.symm
      have hab16Al : (ab 0 + 16#64).toNat % 8 = 0 := by bv_omega
      have hab8Bd : (ab 0 + 8#64).toNat + 8 ≤ 2 ^ 64 := by bv_omega
      have ha24 : (ab 0 + 16#64) + 8#64 = ab 0 + 24#64 := by bv_omega
      rw [ha24]
      refine ProofLib.V4.Tactics.wpOps_call_erased_rule (A := ProofLib.Arm64.V4.arm64V4Arch)
        (spec := mkFwV4 (ab 0 + 8#64) (ab 0 + 16#64))
        (F := ptsToUninit (ab 0) 8 ∗ ptsTo refPtr rdq (leBytes64 valPtr) ∗
          ptsTo fmtPtr .full (leBytes64 dataPtr) ∗
          ptsTo (fmtPtr + 8#64) .full (leBytes64 vt.vtablePtr) ∗
          ptsTo (fmtPtr + 16#64) .full (leBytes32 defaultFmtFlags ++ (leBytes16 0#16 ++ leBytes16 0#16)) ∗
          ptsTo (pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_255Atom.id) .discarded
            lanon_ee2a7c9dd87421076c4efda6f1cccc03_255Atom.bytes ∗
          ptsTo (pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_256Atom.id) .discarded
            lanon_ee2a7c9dd87421076c4efda6f1cccc03_256Atom.bytes)
        (hCall := Or.inr ⟨rfl, rfl, ab 0 + 8#64, ab 0 + 16#64, hab8Bd, rfl⟩)
        (hPre := by
          dsimp only [mkFwV4, mkV4GprSpec, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map,
            matchGprList, envCtx, symAddr, ProofLib.V4.Val.encodeLE, ptsToU64, ptsToU8]
          rw [← hargsPair]
          refine Entails.trans (by sep_perm)
            (sepConj_mono_left _ (pure_sepConj_intro_left
              ⟨rfl, rfl, rfl, rfl, by decide, by decide, hab16Al, hab8Bd⟩ Entails.rfl)))
        (hCont := fun rets => by
          dsimp only [mkFwV4, mkV4GprSpec, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, matchGprList]
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          rcases rets with _ | ⟨v, _ | ⟨_, _⟩⟩
          · dsimp only [matchGprList]; exact Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim False.elim)
          · cases v with
            | int w r0 =>
              cases w with
              | w64 =>
                dsimp only [matchGprList]
                wp_erased_steps
                have hforget32 : (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full valPtr ∗
                    ptsTo (ab 0 + 16#64) .full
                      (leBytes64 (ab 0 + 8#64) ++ leBytes64 (pl.atomAddr polyErrRefFmtAtom.id))) ⊢
                    |==> ptsToUninit (ab 0) 32 := by
                  have h1 : ptsToU64 (ab 0 + 8#64) .full valPtr ⊢ |==> ptsToUninit (ab 0 + 8#64) 8 :=
                    ptsTo_uninit_of_full (ab 0 + 8#64) (leBytes64 valPtr)
                  have h2 : ptsTo (ab 0 + 16#64) .full
                      (leBytes64 (ab 0 + 8#64) ++ leBytes64 (pl.atomAddr polyErrRefFmtAtom.id)) ⊢
                      |==> ptsToUninit (ab 0 + 16#64) 16 :=
                    ptsTo_uninit_of_full (ab 0 + 16#64) _
                  refine Entails.trans (sepConj_mono_right _ (sepConj_mono h1 h2)) ?_
                  refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _)) ?_
                  refine Entails.trans (AtomSep.bupd_frame_l _ _) (bupd_mono ?_)
                  have ha : (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 := by bv_omega
                  rw [← ha, ← ptsToUninit_add (addr := ab 0 + 8#64) (m := 8) (n := 16) (by decide),
                    ← ptsToUninit_add (addr := ab 0) (m := 8) (n := 24) (by decide)]
                  exact Entails.rfl
                refine Entails.trans (Q :=
                  (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full valPtr ∗
                    ptsTo (ab 0 + 16#64) .full
                      (leBytes64 (ab 0 + 8#64) ++ leBytes64 (pl.atomAddr polyErrRefFmtAtom.id))) ∗
                  (ptsTo refPtr rdq (leBytes64 valPtr) ∗ ptsTo valPtr vdq [sub] ∗
                    (ptsTo fmtPtr .full (leBytes64 dataPtr) ∗
                      ptsTo (fmtPtr + 8#64) .full (leBytes64 vt.vtablePtr) ∗
                      ptsTo (fmtPtr + 16#64) .full (leBytes32 defaultFmtFlags ++ (leBytes16 0#16 ++ leBytes16 0#16))) ∗
                    ⌜r0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - 55)))
                  (by
                    have h55 : litPolyErrPrefix.length + 37 = 55 := rfl
                    rw [h55]; dsimp only [ptsToU8]; change _ ⊢ _; sep_cancel) ?_
                refine Entails.trans (sepConj_mono_left _ hforget32) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
                refine sepConj_mono (pure_sepConj_intro_left hab32 (by rw [← hsplit32]; exact Entails.rfl)) ?_
                refine Entails.trans (by sep_perm : _ ⊢
                  (ptsTo refPtr rdq (leBytes64 valPtr) ∗ ptsTo valPtr vdq [sub]) ∗
                  (ptsTo fmtPtr .full (leBytes64 dataPtr) ∗
                    ptsTo (fmtPtr + 8#64) .full (leBytes64 vt.vtablePtr) ∗
                    ptsTo (fmtPtr + 16#64) .full (leBytes32 defaultFmtFlags ++ (leBytes16 0#16 ++ leBytes16 0#16))) ∗
                  (⌜r0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - 55))) ?_
                refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
                refine Entails.trans ?_ (sepExists_intro _ r0)
                refine pure_sepConj_elim_left fun hr0 => pure_sepConj_intro_left ⟨rfl, hr0⟩ Entails.rfl
              | _ => dsimp only [matchGprList]; exact Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim False.elim)
            | _ => dsimp only [matchGprList]; exact Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim False.elim)
          · cases v with
            | int w _ => cases w <;> (dsimp only [matchGprList]; exact Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim False.elim))
            | _ => dsimp only [matchGprList]; exact Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim False.elim))
    · have hcond : ((2#32).ule (BitVec.truncate 32 (BitVec.zeroExtend 64 sub)) &&
          !BitVec.truncate 32 (BitVec.zeroExtend 64 sub) - 2#32 == 0#32) = true := by
        have hge : (2#32).ule (BitVec.truncate 32 (BitVec.zeroExtend 64 sub)) = true := by
          simp [BitVec.ule]; bv_omega
        have hne : (BitVec.truncate 32 (BitVec.zeroExtend 64 sub) - 2#32 == 0#32) = false := by
          simp; intro h; bv_omega
        rw [hge, hne]; rfl
      have hne0 : (BitVec.zeroExtend 64 sub - 2#64 == 0#64) = false := by
        simp; intro h; bv_omega
      simp only [hcond, ↓reduceIte, hne0, Bool.false_eq_true]
      wp_erased_steps
      by_cases hsub3 : sub = 3#8
      · subst hsub3
        simp only [show (!BitVec.zeroExtend 64 3#8 - 2#64 - 1#64 == 0#64) = false by decide,
          Bool.false_eq_true, ↓reduceIte]
        wp_erased_steps
        refine ProofLib.V4.Tactics.wpTerm_tailCall_erased (A := ProofLib.Arm64.V4.arm64V4Arch)
          (spec := mkWsTailV4 ab lanon_ee2a7c9dd87421076c4efda6f1cccc03_255Atom)
          (F := ptsTo refPtr rdq (leBytes64 valPtr) ∗ ptsTo valPtr vdq [3#8] ∗
            ptsTo (pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_256Atom.id) .discarded
              lanon_ee2a7c9dd87421076c4efda6f1cccc03_256Atom.bytes)
          (Or.inl ⟨rfl, rfl, lanon_ee2a7c9dd87421076c4efda6f1cccc03_255Atom, by decide, rfl⟩)
          (by
            dsimp only [mkWsTailV4, mkBfmtWsV4, mkV4GprSpec, ProofLib.V4.envGetList,
              ProofLib.V4.envGet, List.map, matchGprList, envCtx, symAddr, ProofLib.Arm64.V4.arm64V4Arch]
            refine Entails.trans (by sep_perm)
              (sepConj_mono_left _ (sepConj_mono_right _
                (pure_sepConj_intro_left
                  ⟨BitVec.zero_or, BitVec.zero_or, by decide, hfmtAl, hfmt24, h255Bd⟩
                  Entails.rfl))))
          (fun rets => by
            dsimp only [mkWsTailV4, mkBfmtWsV4, mkV4GprSpec, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, matchGprList]
            simp only [List.getD_cons_zero, List.getD_cons_succ]
            refine Entails.trans ?_ (AtomSep.bupd_intro _)
            rcases rets with _ | ⟨v, _ | ⟨_, _⟩⟩
            · dsimp only [matchGprList]; exact Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim False.elim)
            · cases v with
              | int w r0 =>
                cases w with
                | w64 =>
                  dsimp only [matchGprList]
                  have hle : lanon_ee2a7c9dd87421076c4efda6f1cccc03_255Atom.bytes.length ≤ 55 := by decide
                  have hmono := vt.recv_mono dataPtr (r1 := rem - 55)
                    (r2 := rem - lanon_ee2a7c9dd87421076c4efda6f1cccc03_255Atom.bytes.length) (by omega)
                  refine Entails.trans (Q :=
                    (ptsTo refPtr rdq (leBytes64 valPtr) ∗ ptsTo valPtr vdq [3#8]) ∗
                    ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
                    (⌜r0.truncate 32 = 0#32⌝ ∗
                      vt.recv dataPtr (rem - lanon_ee2a7c9dd87421076c4efda6f1cccc03_255Atom.bytes.length)))
                    (by change _ ∗ _ ⊢ _; sep_cancel) ?_
                  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
                  refine Entails.trans ?_ (sepExists_intro _ r0)
                  refine pure_sepConj_elim_left fun hr0 => pure_sepConj_intro_left ⟨rfl, hr0⟩ hmono
                | _ => dsimp only [matchGprList]; exact Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim False.elim)
              | _ => dsimp only [matchGprList]; exact Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim False.elim)
            · cases v with
              | int w _ => cases w <;> (dsimp only [matchGprList]; exact Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim False.elim))
              | _ => dsimp only [matchGprList]; exact Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim False.elim))
      · have hne1 : (!BitVec.zeroExtend 64 sub - 2#64 - 1#64 == 0#64) = true := by
          have hnz3 : sub.toNat ≠ 3 := fun h => hsub3 (BitVec.eq_of_toNat_eq h)
          simp; intro h; apply hnz3; bv_omega
        simp only [hne1, ↓reduceIte]
        wp_erased_steps
        refine ProofLib.V4.Tactics.wpTerm_tailCall_erased (A := ProofLib.Arm64.V4.arm64V4Arch)
          (spec := mkWsTailV4 ab lanon_ee2a7c9dd87421076c4efda6f1cccc03_256Atom)
          (F := ptsTo refPtr rdq (leBytes64 valPtr) ∗ ptsTo valPtr vdq [sub] ∗
            ptsTo (pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_255Atom.id) .discarded
              lanon_ee2a7c9dd87421076c4efda6f1cccc03_255Atom.bytes)
          (Or.inl ⟨rfl, rfl, lanon_ee2a7c9dd87421076c4efda6f1cccc03_256Atom, by decide, rfl⟩)
          (by
            dsimp only [mkWsTailV4, mkBfmtWsV4, mkV4GprSpec, ProofLib.V4.envGetList,
              ProofLib.V4.envGet, List.map, matchGprList, envCtx, symAddr, ProofLib.Arm64.V4.arm64V4Arch]
            refine Entails.trans (by sep_perm)
              (sepConj_mono_left _ (sepConj_mono_right _
                (pure_sepConj_intro_left
                  ⟨BitVec.zero_or, BitVec.zero_or, by decide, hfmtAl, hfmt24, h256Bd⟩
                  Entails.rfl))))
          (fun rets => by
            dsimp only [mkWsTailV4, mkBfmtWsV4, mkV4GprSpec, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, matchGprList]
            simp only [List.getD_cons_zero, List.getD_cons_succ]
            refine Entails.trans ?_ (AtomSep.bupd_intro _)
            rcases rets with _ | ⟨v, _ | ⟨_, _⟩⟩
            · dsimp only [matchGprList]; exact Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim False.elim)
            · cases v with
              | int w r0 =>
                cases w with
                | w64 =>
                  dsimp only [matchGprList]
                  have hle : lanon_ee2a7c9dd87421076c4efda6f1cccc03_256Atom.bytes.length ≤ 55 := by decide
                  have hmono := vt.recv_mono dataPtr (r1 := rem - 55)
                    (r2 := rem - lanon_ee2a7c9dd87421076c4efda6f1cccc03_256Atom.bytes.length) (by omega)
                  refine Entails.trans (Q :=
                    (ptsTo refPtr rdq (leBytes64 valPtr) ∗ ptsTo valPtr vdq [sub]) ∗
                    ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
                    (⌜r0.truncate 32 = 0#32⌝ ∗
                      vt.recv dataPtr (rem - lanon_ee2a7c9dd87421076c4efda6f1cccc03_256Atom.bytes.length)))
                    (by change _ ∗ _ ⊢ _; sep_cancel) ?_
                  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
                  refine Entails.trans ?_ (sepExists_intro _ r0)
                  refine pure_sepConj_elim_left fun hr0 => pure_sepConj_intro_left ⟨rfl, hr0⟩ hmono
                | _ => dsimp only [matchGprList]; exact Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim False.elim)
              | _ => dsimp only [matchGprList]; exact Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim False.elim)
            · cases v with
              | int w _ => cases w <;> (dsimp only [matchGprList]; exact Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim False.elim))
              | _ => dsimp only [matchGprList]; exact Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim False.elim))
  intro rb cap hsp hcap
  have hcap' : cliSpqrEncErrDisplay_hints.frameSize + fwStack ≤ cap := by
    dsimp only [bfmtArgSpec] at hcap
    change 48 + fwStack ≤ cap; dsimp [fwStack]; omega
  have hReach := hAbi rb cap hsp hcap'
  refine Reaches.mono_pre (P' := ⌜(pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_255Atom.id).toNat +
      lanon_ee2a7c9dd87421076c4efda6f1cccc03_255Atom.bytes.length ≤ 2 ^ 64 ∧
    (pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_256Atom.id).toNat +
      lanon_ee2a7c9dd87421076c4efda6f1cccc03_256Atom.bytes.length ≤ 2 ^ 64⌝ ∗
    (ctx ∗ ptsTo (pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_255Atom.id) .discarded
      lanon_ee2a7c9dd87421076c4efda6f1cccc03_255Atom.bytes ∗
     ptsTo (pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_256Atom.id) .discarded
      lanon_ee2a7c9dd87421076c4efda6f1cccc03_256Atom.bytes ∗
     AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗
     (bfmtArgSpec vt (160 + vt.stackNeed) 55 (ptsToU64 refPtr rdq valPtr ∗ ptsToU8 valPtr vdq sub)
       refPtr fmtPtr dataPtr rem).pre rb))
    (by
      refine roData_ctx_extract hro255 fun h255Bd => ?_
      refine roData_ctx_extract hro256 fun h256Bd => ?_
      exact pure_sepConj_intro_left ⟨h255Bd, h256Bd⟩ (by sep_perm))
    (Reaches.pure_left fun ⟨h255Bd, h256Bd⟩ => ?_)
  refine Reaches.conseq ?_ (fun _ => ?_) hReach
  · dsimp only [bfmtArgSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, topSpec]
    have hread : ProofLib.Arm64.V4.readCallConvArgs cliSpqrEncErrDisplay_cc rb =
        [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
    rw [hread]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜rb.x0 = refPtr ∧ rb.x1 = fmtPtr⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_
    refine Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨by simp [hx0, hx1], h255Bd, h256Bd⟩ Entails.rfl))))
  · refine sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' => ?_)
    dsimp only [bfmtArgSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, topSpec]
    have hread : ProofLib.Arm64.V4.readCallConvRets cliSpqrEncErrDisplay_cc rb' = [.int .w64 rb'.x0] := rfl
    rw [hread]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_))))
    refine AtomSep.sepExists_elim fun r0 => pure_sepConj_elim_left fun ⟨hEq, hr0⟩ => ?_
    injection hEq with hEq1; cases hEq1
    exact pure_sepConj_intro_left hr0 Entails.rfl

private def spqrErrSymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  match cliSpqrErrorFmt_hints.callees.find? (·.sym == s) with
  | some d => pl.resolveTarget d.target d.addend
  | none =>
    match cliSpqrErrorFmt_hints.syms.find? (·.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none =>
      match cliSpqrErrorFmt_hints.dataRefs.find? (·.sym == s) with
      | some d => pl.resolveTarget d.target d.addend
      | none => pl.atomAddr spqrErrorFmtAtom.id

private theorem spqrErrorFmt_veneers_ok {pl : LinkPlacement} (hpl : SpqrErrorFmtPlacement pl) :
    emp ⊢ AtomVeneersLoaded spqrErrorFmtAtom pl := by
  have hall : spqrErrorFmtAtom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) ||
      decide (r.offset = 0x44 ∨ r.offset = 0x70 ∨ r.offset = 0xa8 ∨ r.offset = 0xe0 ∨
        r.offset = 0x10c ∨ r.offset = 0x148 ∨ r.offset = 0x174 ∨ r.offset = 0x194 ∨
        r.offset = 0x1b4 ∨ r.offset = 0x1d4 ∨ r.offset = 0x1f4 ∨ r.offset = 0x220 ∨
        r.offset = 0x268 ∨ r.offset = 0x2a0 ∨ r.offset = 0x2d8 ∨ r.offset = 0x304)) = true := by
    decide +kernel
  refine atomVeneersLoaded_of_relocs fun r hr hkind => ?_
  have h1 := List.all_eq_true.mp hall r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  simp only [hk, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
  rcases h1 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
  · exact hpl.ven_err_44
  · exact hpl.ven_err_70
  · exact hpl.ven_err_a8
  · exact hpl.ven_err_e0
  · exact hpl.ven_err_10c
  · exact hpl.ven_err_148
  · exact hpl.ven_err_174
  · exact hpl.ven_err_194
  · exact hpl.ven_err_1b4
  · exact hpl.ven_err_1d4
  · exact hpl.ven_err_1f4
  · exact hpl.ven_err_220
  · exact hpl.ven_err_268
  · exact hpl.ven_err_2a0
  · exact hpl.ven_err_2d8
  · exact hpl.ven_err_304

private theorem cliSpqrErrorFmt_no_call3 :
    cliSpqrErrorFmt_l1.blocks.all (fun b =>
      b.ops.all fun op => match op with | .call 3 _ _ => false | _ => true) = true := by
  decide +kernel

private theorem cliSpqrErrorFmt_syms_ok (pl : LinkPlacement) :
    ∀ desc ∈ cliSpqrErrorFmt_hints.syms,
      spqrErrSymAddr pl desc.sym = pl.resolveTarget desc.target desc.addend := by
  intro desc hmem
  simp only [cliSpqrErrorFmt_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem ptsTo_split_head {ptr : BitVec 64} {dq : Dfrac} {b : BitVec 8} {tl : List (BitVec 8)}
    (hlen : tl.length + 1 ≤ 2 ^ 64) :
    ptsTo ptr dq (b :: tl) = (ptsTo ptr dq [b] ∗ ptsTo (ptr + 1#64) dq tl) := by
  have hp := ptsTo_append (addr := ptr) (dq := dq) (bs1 := [b]) (bs2 := tl) (by simpa [Nat.add_comm] using hlen)
  simpa using hp

private def spqrErrJtByte : Error → BitVec 8
  | .stateDecode => 0#8
  | .notImplemented => 108#8
  | .msgDecode => 76#8
  | .macVerifyFailed => 92#8
  | .epochOutOfRange _ => 36#8
  | .encodingDecoding => 116#8
  | .serialization => 148#8
  | .versionMismatch => 100#8
  | .minimumVersion => 176#8
  | .keyJump _ _ => 58#8
  | .keyTrimmed _ => 162#8
  | .keyAlreadyRequested _ => 22#8
  | .erroneousDataReceived => 50#8
  | .sendKeyEpochDecreased _ _ => 130#8
  | .invalidParams _ => 8#8
  | .chainNotAvailable => 84#8

private theorem spqrErr_jt_take_eq (err : Error) :
    (spqrErrorFmtJtAtom.bytes.drop (spqrErrorTag err).toNat).take 1 = [spqrErrJtByte err] := by
  cases err <;> dsimp only [spqrErrorTag, spqrErrJtByte] <;> decide

private theorem spqrErr_jt_addr (pl : LinkPlacement) (b : BitVec 8) :
    pl.atomAddr spqrErrorFmtJtAtom.id + BitVec.ofNat 64 b.toNat =
      spqrErrSymAddr pl 0 + BitVec.zeroExtend 64 b := by
  change pl.atomAddr spqrErrorFmtJtAtom.id + BitVec.ofNat 64 b.toNat =
    pl.resolveTarget (.atom spqrErrorFmtJtAtom.id 0) 0 + BitVec.zeroExtend 64 b
  rw [resolveTarget_atom_zero]
  congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]

private theorem spqrErr_jt_byte_extract {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hjt : ctx ⊢ RODataAtomLoaded spqrErrorFmtJtAtom pl) (err : Error) :
    ctx ⊢ ptsTo (pl.atomAddr spqrErrorFmtJtAtom.id + BitVec.ofNat 64 (spqrErrorTag err).toNat) .discarded
      [spqrErrJtByte err] := by
  have hsub : (spqrErrorTag err).toNat + 1 ≤ spqrErrorFmtJtAtom.size := by
    cases err <;> dsimp only [spqrErrorTag] <;> decide
  refine hjt.trans ?_
  rw [← spqrErr_jt_take_eq err]
  exact roDataAtomLoaded_extract_slice hsub

private theorem bfmt_spqr_error_0_lower {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (fmtPtr dataPtr : BitVec 64) (rem : Nat) (hrem : 71 ≤ rem)
    (hpl : SpqrErrorFmtPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctx : ctx ⊢ SpqrErrorFmtCodeCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    let mkWsTailV4 (ab : ProofLib.V4.AllocaId → BitVec 64) (ro : ObjDataAtom) : V4CallSpec SepProp :=
      let base := mkBfmtWsV4 vt pl fmtPtr dataPtr rem ro
      { base with pre := fun args => ProofLib.Arm64.V4.allocaRes cliSpqrErrorFmt_l1.allocas ab ∗ base.pre args }
    let envCtx (ab : ProofLib.V4.AllocaId → BitVec 64) : Arm64EnvCtx :=
      { symAddr := spqrErrSymAddr pl
        calls := fun s cc sp =>
          s = 3 ∧ cc = 1 ∧ ∃ ro : ObjDataAtom, ro.bytes.length ≤ 71 ∧ sp = mkWsTailV4 ab ro
        callsInd := fun _ _ _ => False
        callConvs := cliSpqrErrorFmt_ccTable }
    ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit
      (pl.atomAddr spqrErrorFmtAtom.id) ctx envCtx cliSpqrErrorFmt_cc
      (cliSpqrErrorFmt_hints.frameSize + (368 + vt.stackNeed)) .sysv
      (ProofLib.Arm64.V4.FrameChunksAbLayout cliSpqrErrorFmt_hints.frameSize cliSpqrErrorFmt_hints.chunks)
      cliSpqrErrorFmt_l1 := by
  intro mkWsTailV4 envCtx
  have hcode : ctx ⊢ CodeAtomLoaded spqrErrorFmtAtom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hVen : ctx ⊢ AtomVeneersLoaded spqrErrorFmtAtom pl :=
    Entails.trans (affine_elim ctx) (spqrErrorFmt_veneers_ok hpl)
  refine ProofLib.Arm64.V4.arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailAlloca onExit
    spqrErrorFmtAtom pl ctx cliSpqrErrorFmt_ccTable cliSpqrErrorFmt_cc
    cliSpqrErrorFmt_hints cliSpqrErrorFmt_l1 envCtx (368 + vt.stackNeed)
    (fun _ => vt.stackNeed) (fun d => d.stackNeed)
    rfl (fun _ h => h) (by rfl) hcode hVen cliSpqrErrorFmt_atom_ok
    (fun d hd _ => by
      simp only [cliSpqrErrorFmt_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> omega)
    (fun d hd _ => by
      simp only [cliSpqrErrorFmt_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> omega)
    (by intro _ h; cases h)
    (fun ab desc calleeCc sig spec _ hHasCall hmem _ _ hCall => by
      simp only [cliSpqrErrorFmt_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exfalso
        rcases hHasCall with ⟨b, hb, argVars, hop⟩
        have h1 := List.all_eq_true.mp cliSpqrErrorFmt_no_call3 b hb
        have h2 := List.all_eq_true.mp h1 (.call 3 1 argVars) hop
        cases h2
      · rcases hCall with ⟨h6, _⟩; cases h6)
    (fun ab desc calleeCc sig spec _ _ hmem hLk hSig hCall => by
      simp only [cliSpqrErrorFmt_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · rcases hCall with ⟨_, _, ro, hlen, rfl⟩
        have hcc : calleeCc = aapcs64CallConv 3 1 0 0 false := Option.some.inj hLk.symm; subst hcc
        rw [ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 3 1 vt.stackNeed .sysv (by decide) (by decide)] at hSig
        injection hSig with hsig; subst hsig
        refine ⟨mkBfmtWsV4 vt pl fmtPtr dataPtr rem ro,
          fun _ => AtomSep.bupd_intro _, fun _ _ => Entails.rfl, rfl, ?_⟩
        rw [resolveTarget_sym_zero]
        exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
          (fun _ => by dsimp [bfmtFormatterWriteStrSpec, mkBfmtWsV4]; exact Entails.refl _)
          (fun _ _ => by dsimp [bfmtFormatterWriteStrSpec, mkBfmtWsV4]; exact Entails.refl _)
          (bfmt_formatter_write_str_ok vt fmtPtr dataPtr .full defaultFmtFlags 0#16 0#16
            (pl.atomAddr ro.id) .discarded ro.bytes rem (by omega) hplEx hctxEx)
      · rcases hCall with ⟨h6, _⟩; cases h6)
    (hDataRefs := fun _ desc _ hmem => by
      simp only [cliSpqrErrorFmt_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl
      dsimp only [envCtx, spqrErrSymAddr]; exact BitVec.add_zero _)
    (hSyms := fun _ desc _ hmem => cliSpqrErrorFmt_syms_ok pl desc hmem)

private theorem bfmt_spqr_error_0_tail_post {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (vt : BoundedFmtVtable onExit ctx)
    (selfPtr fmtPtr dataPtr : BitVec 64) (dq : Dfrac) (err : Error) (rem : Nat)
    (ro : ObjDataAtom) (bs : List (BitVec 8))
    (hrem : 71 ≤ rem) (hlen_le : ro.bytes.length ≤ 71)
    (hself24 : selfPtr.toNat + 24 ≤ 2 ^ 64) (hm : SpqrErrorBytesMatch bs err)
    (hnp : match err with | .invalidParams _ => False | _ => True)
    (rets : List Val) :
    ((mkBfmtWsV4 vt pl fmtPtr dataPtr rem ro).post
        (ProofLib.V4.envGetList
          (.int .w64 (BitVec.ofNat 64 ro.bytes.length) ::
           .int .w32 (BitVec.ofNat 32 ro.bytes.length) ::
           .int .w64 (pl.atomAddr ro.id) ::
           .int .w64 0#64 ::
           .int .w64 fmtPtr ::
           .int .w64 0#64 ::
           .int .w64 (pl.atomAddr ro.id) ::
           []) [4, 2, 0]) rets ∗
      ptsTo selfPtr dq bs ∗
      ptsTo (spqrErrSymAddr pl 0 + BitVec.zeroExtend 64 (spqrErrorTag err)) .discarded
        [spqrErrJtByte err]) ⊢
    |==> (SpqrErrorOwn selfPtr dq err ∗
      ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
      ∃ₛ r0 : BitVec 64, ⌜rets = [.int .w64 r0] ∧ r0.truncate 32 = 0#32⌝ ∗
      vt.recv dataPtr (rem - 71)) := by
  dsimp only [mkBfmtWsV4, mkV4GprSpec, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, matchGprList]
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  rcases rets with _ | ⟨v, _ | ⟨_, _⟩⟩
  · dsimp only [matchGprList]; exact Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim False.elim)
  · cases v with
    | int w r0 =>
      cases w with
      | w64 =>
        dsimp only [matchGprList]
        have hmono := vt.recv_mono dataPtr (r1 := rem - 71) (r2 := rem - ro.bytes.length) (by omega)
        have herr := mk_non_param_err_own (dq := dq) hself24 hm hnp
        refine Entails.trans (Q :=
          ptsTo selfPtr dq bs ∗
          ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
          (⌜r0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - ro.bytes.length)))
          (by sep_cancel) ?_
        refine sepConj_mono herr (sepConj_mono_right _ ?_)
        refine Entails.trans ?_ (sepExists_intro _ r0)
        exact pure_sepConj_elim_left fun hr0 => pure_sepConj_intro_left ⟨rfl, hr0⟩ hmono
      | _ => dsimp only [matchGprList]; exact Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim False.elim)
    | _ => dsimp only [matchGprList]; exact Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim False.elim)
  · cases v with
    | int w _ => cases w <;> (dsimp only [matchGprList]; exact Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim False.elim))
    | _ => dsimp only [matchGprList]; exact Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim False.elim)

theorem bfmt_spqr_error_0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (selfPtr fmtPtr dataPtr : BitVec 64) (dq : Dfrac) (err : Error) (rem : Nat)
    (hrem : 71 ≤ rem) (hfmtAl : fmtPtr.toNat % 8 = 0) (hfmt24 : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hpl : SpqrErrorFmtPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctx : ctx ⊢ SpqrErrorFmtCodeCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl)
    (hb : nonParamBucket err = 0) :
    AbiCallOk onExit (pl.atomAddr spqrErrorFmtAtom.id) ctx
      (bfmtArgSpec vt (448 + vt.stackNeed) 71 (SpqrErrorOwn selfPtr dq err)
        selfPtr fmtPtr dataPtr rem) := by
  have hjt : ctx ⊢ RODataAtomLoaded spqrErrorFmtJtAtom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hLower := bfmt_spqr_error_0_lower vt fmtPtr dataPtr rem hrem hpl hplEx hctx hctxEx
  let roOf : Error → ObjDataAtom
    | .stateDecode => lanon_ee2a7c9dd87421076c4efda6f1cccc03_347Atom
    | .notImplemented => lanon_ee2a7c9dd87421076c4efda6f1cccc03_348Atom
    | .msgDecode => lanon_ee2a7c9dd87421076c4efda6f1cccc03_349Atom
    | .macVerifyFailed => lanon_ee2a7c9dd87421076c4efda6f1cccc03_350Atom
    | .versionMismatch => lanon_ee2a7c9dd87421076c4efda6f1cccc03_354Atom
    | .minimumVersion => lanon_ee2a7c9dd87421076c4efda6f1cccc03_355Atom
    | .erroneousDataReceived => lanon_ee2a7c9dd87421076c4efda6f1cccc03_359Atom
    | .chainNotAvailable => lanon_ee2a7c9dd87421076c4efda6f1cccc03_362Atom
    | _ => lanon_ee2a7c9dd87421076c4efda6f1cccc03_347Atom
  let ro := roOf err
  have hro : ctx ⊢ RODataAtomLoaded ro pl := by
    cases err <;> (dsimp only [ro, roOf]; exact Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel))
  have hjtSlice := spqrErr_jt_byte_extract hjt err
  let topSpec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args =>
        ⌜args = [.int .w64 selfPtr, .int .w64 fmtPtr] ∧
          (pl.atomAddr ro.id).toNat + ro.bytes.length ≤ 2 ^ 64⌝ ∗
        SpqrErrorOwn selfPtr dq err ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
        vt.recv dataPtr rem ∗
        ptsTo (pl.atomAddr spqrErrorFmtJtAtom.id + BitVec.ofNat 64 (spqrErrorTag err).toNat) .discarded
          [spqrErrJtByte err] ∗
        ptsTo (pl.atomAddr ro.id) .discarded ro.bytes
      post := fun _ rets =>
        SpqrErrorOwn selfPtr dq err ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
        ∃ₛ r0 : BitVec 64, ⌜rets = [.int .w64 r0] ∧ r0.truncate 32 = 0#32⌝ ∗
        vt.recv dataPtr (rem - 71) }
  have hAbi := ProofLib.Arm64.V4.abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAlloca
    (spec := topSpec) hLower fun args ab _ => by
    dsimp only [topSpec]
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hArgs, hroBd⟩ => ?_
    subst hArgs
    dsimp only [SpqrErrorOwn]
    refine Entails.trans (by simp only [sepExists_sepConj_left]; exact Entails.rfl) (AtomSep.sepExists_elim fun bs => ?_)
    refine Entails.trans (by sep_perm : _ ⊢ ⌜selfPtr.toNat + 24 ≤ 2 ^ 64 ∧ SpqrErrorBytesMatch bs err⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hself24, hm⟩ => ?_
    have hlen24 : bs.length = 24 := hm.1
    have htag0 : bs[0]? = some (spqrErrorTag err) := hm.2.1
    have hbs_cons : bs = spqrErrorTag err :: bs.drop 1 := by
      rcases bs with _ | ⟨b0, tl⟩ <;> simp at hlen24 htag0; subst htag0; rfl
    have htl_len : (bs.drop 1).length + 1 ≤ 2 ^ 64 := by simp [hlen24]
    have hsplit : ptsTo selfPtr dq bs = (ptsTo selfPtr dq [spqrErrorTag err] ∗ ptsTo (selfPtr + 1#64) dq (bs.drop 1)) := by
      conv_lhs => rw [hbs_cons]
      exact ptsTo_split_head htl_len
    rw [hsplit, spqrErr_jt_addr]
    cases err with
    | stateDecode =>
      dsimp only [spqrErrorTag, spqrErrJtByte, ro, roOf] at *
      prog_steps
      apply ProofLib.Core.V5.wpTerm_switch_erased (A := ProofLib.Arm64.V4.arm64V4Arch)
        (idx := 0) (tgt := 1) (argVars := [73]) (vals := [.int .w64 fmtPtr]) rfl (by decide) rfl
      prog_steps
      refine ProofLib.V4.Tactics.wpTerm_tailCall_erased (A := ProofLib.Arm64.V4.arm64V4Arch)
        (spec := { mkBfmtWsV4 vt pl fmtPtr dataPtr rem lanon_ee2a7c9dd87421076c4efda6f1cccc03_347Atom with
          pre := fun a => ProofLib.Arm64.V4.allocaRes cliSpqrErrorFmt_l1.allocas ab ∗
            (mkBfmtWsV4 vt pl fmtPtr dataPtr rem lanon_ee2a7c9dd87421076c4efda6f1cccc03_347Atom).pre a })
        (F := ptsTo selfPtr dq bs ∗
          ptsTo (spqrErrSymAddr pl 0 + BitVec.zeroExtend 64 0#8) .discarded [0#8])
        ⟨rfl, rfl, lanon_ee2a7c9dd87421076c4efda6f1cccc03_347Atom, by decide, rfl⟩
        (by
          dsimp only [mkBfmtWsV4, mkV4GprSpec, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map,
            matchGprList, ProofLib.Arm64.V4.arm64V4Arch]
          rw [hsplit]
          refine Entails.trans (by sep_perm)
            (sepConj_mono_left _ (sepConj_mono_right _
              (pure_sepConj_intro_left
                ⟨rfl, by change pl.resolveTarget (.atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_347Atom.id 0) 0 = _; exact resolveTarget_atom_zero _ _, by decide, hfmtAl, hfmt24, hroBd⟩
                Entails.rfl))))
        (fun rets => bfmt_spqr_error_0_tail_post vt selfPtr fmtPtr dataPtr dq .stateDecode rem
          lanon_ee2a7c9dd87421076c4efda6f1cccc03_347Atom bs hrem (by decide) hself24 hm trivial rets)
    | notImplemented =>
      dsimp only [spqrErrorTag, spqrErrJtByte, ro, roOf] at *
      prog_steps
      apply ProofLib.Core.V5.wpTerm_switch_erased (A := ProofLib.Arm64.V4.arm64V4Arch)
        (idx := 1) (tgt := 11) (argVars := [73]) (vals := [.int .w64 fmtPtr]) rfl (by decide) rfl
      prog_steps
      refine ProofLib.V4.Tactics.wpTerm_tailCall_erased (A := ProofLib.Arm64.V4.arm64V4Arch)
        (spec := { mkBfmtWsV4 vt pl fmtPtr dataPtr rem lanon_ee2a7c9dd87421076c4efda6f1cccc03_348Atom with
          pre := fun a => ProofLib.Arm64.V4.allocaRes cliSpqrErrorFmt_l1.allocas ab ∗
            (mkBfmtWsV4 vt pl fmtPtr dataPtr rem lanon_ee2a7c9dd87421076c4efda6f1cccc03_348Atom).pre a })
        (F := ptsTo selfPtr dq bs ∗
          ptsTo (spqrErrSymAddr pl 0 + BitVec.zeroExtend 64 1#8) .discarded [108#8])
        ⟨rfl, rfl, lanon_ee2a7c9dd87421076c4efda6f1cccc03_348Atom, by decide, rfl⟩
        (by
          dsimp only [mkBfmtWsV4, mkV4GprSpec, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map,
            matchGprList, ProofLib.Arm64.V4.arm64V4Arch]
          rw [hsplit]
          refine Entails.trans (by sep_perm)
            (sepConj_mono_left _ (sepConj_mono_right _
              (pure_sepConj_intro_left
                ⟨rfl, by change pl.resolveTarget (.atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_348Atom.id 0) 0 = _; exact resolveTarget_atom_zero _ _, by decide, hfmtAl, hfmt24, hroBd⟩
                Entails.rfl))))
        (fun rets => bfmt_spqr_error_0_tail_post vt selfPtr fmtPtr dataPtr dq .notImplemented rem
          lanon_ee2a7c9dd87421076c4efda6f1cccc03_348Atom bs hrem (by decide) hself24 hm trivial rets)
    | msgDecode =>
      dsimp only [spqrErrorTag, spqrErrJtByte, ro, roOf] at *
      prog_steps
      apply ProofLib.Core.V5.wpTerm_switch_erased (A := ProofLib.Arm64.V4.arm64V4Arch)
        (idx := 2) (tgt := 7) (argVars := [73]) (vals := [.int .w64 fmtPtr]) rfl (by decide) rfl
      prog_steps
      refine ProofLib.V4.Tactics.wpTerm_tailCall_erased (A := ProofLib.Arm64.V4.arm64V4Arch)
        (spec := { mkBfmtWsV4 vt pl fmtPtr dataPtr rem lanon_ee2a7c9dd87421076c4efda6f1cccc03_349Atom with
          pre := fun a => ProofLib.Arm64.V4.allocaRes cliSpqrErrorFmt_l1.allocas ab ∗
            (mkBfmtWsV4 vt pl fmtPtr dataPtr rem lanon_ee2a7c9dd87421076c4efda6f1cccc03_349Atom).pre a })
        (F := ptsTo selfPtr dq bs ∗
          ptsTo (spqrErrSymAddr pl 0 + BitVec.zeroExtend 64 2#8) .discarded [76#8])
        ⟨rfl, rfl, lanon_ee2a7c9dd87421076c4efda6f1cccc03_349Atom, by decide, rfl⟩
        (by
          dsimp only [mkBfmtWsV4, mkV4GprSpec, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map,
            matchGprList, ProofLib.Arm64.V4.arm64V4Arch]
          rw [hsplit]
          refine Entails.trans (by sep_perm)
            (sepConj_mono_left _ (sepConj_mono_right _
              (pure_sepConj_intro_left
                ⟨rfl, by change pl.resolveTarget (.atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_349Atom.id 0) 0 = _; exact resolveTarget_atom_zero _ _, by decide, hfmtAl, hfmt24, hroBd⟩
                Entails.rfl))))
        (fun rets => bfmt_spqr_error_0_tail_post vt selfPtr fmtPtr dataPtr dq .msgDecode rem
          lanon_ee2a7c9dd87421076c4efda6f1cccc03_349Atom bs hrem (by decide) hself24 hm trivial rets)
    | macVerifyFailed =>
      dsimp only [spqrErrorTag, spqrErrJtByte, ro, roOf] at *
      prog_steps
      apply ProofLib.Core.V5.wpTerm_switch_erased (A := ProofLib.Arm64.V4.arm64V4Arch)
        (idx := 3) (tgt := 9) (argVars := [73]) (vals := [.int .w64 fmtPtr]) rfl (by decide) rfl
      prog_steps
      refine ProofLib.V4.Tactics.wpTerm_tailCall_erased (A := ProofLib.Arm64.V4.arm64V4Arch)
        (spec := { mkBfmtWsV4 vt pl fmtPtr dataPtr rem lanon_ee2a7c9dd87421076c4efda6f1cccc03_350Atom with
          pre := fun a => ProofLib.Arm64.V4.allocaRes cliSpqrErrorFmt_l1.allocas ab ∗
            (mkBfmtWsV4 vt pl fmtPtr dataPtr rem lanon_ee2a7c9dd87421076c4efda6f1cccc03_350Atom).pre a })
        (F := ptsTo selfPtr dq bs ∗
          ptsTo (spqrErrSymAddr pl 0 + BitVec.zeroExtend 64 3#8) .discarded [92#8])
        ⟨rfl, rfl, lanon_ee2a7c9dd87421076c4efda6f1cccc03_350Atom, by decide, rfl⟩
        (by
          dsimp only [mkBfmtWsV4, mkV4GprSpec, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map,
            matchGprList, ProofLib.Arm64.V4.arm64V4Arch]
          rw [hsplit]
          refine Entails.trans (by sep_perm)
            (sepConj_mono_left _ (sepConj_mono_right _
              (pure_sepConj_intro_left
                ⟨rfl, by change pl.resolveTarget (.atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_350Atom.id 0) 0 = _; exact resolveTarget_atom_zero _ _, by decide, hfmtAl, hfmt24, hroBd⟩
                Entails.rfl))))
        (fun rets => bfmt_spqr_error_0_tail_post vt selfPtr fmtPtr dataPtr dq .macVerifyFailed rem
          lanon_ee2a7c9dd87421076c4efda6f1cccc03_350Atom bs hrem (by decide) hself24 hm trivial rets)
    | versionMismatch =>
      dsimp only [spqrErrorTag, spqrErrJtByte, ro, roOf] at *
      prog_steps
      apply ProofLib.Core.V5.wpTerm_switch_erased (A := ProofLib.Arm64.V4.arm64V4Arch)
        (idx := 7) (tgt := 10) (argVars := [73]) (vals := [.int .w64 fmtPtr]) rfl (by decide) rfl
      prog_steps
      refine ProofLib.V4.Tactics.wpTerm_tailCall_erased (A := ProofLib.Arm64.V4.arm64V4Arch)
        (spec := { mkBfmtWsV4 vt pl fmtPtr dataPtr rem lanon_ee2a7c9dd87421076c4efda6f1cccc03_354Atom with
          pre := fun a => ProofLib.Arm64.V4.allocaRes cliSpqrErrorFmt_l1.allocas ab ∗
            (mkBfmtWsV4 vt pl fmtPtr dataPtr rem lanon_ee2a7c9dd87421076c4efda6f1cccc03_354Atom).pre a })
        (F := ptsTo selfPtr dq bs ∗
          ptsTo (spqrErrSymAddr pl 0 + BitVec.zeroExtend 64 7#8) .discarded [100#8])
        ⟨rfl, rfl, lanon_ee2a7c9dd87421076c4efda6f1cccc03_354Atom, by decide, rfl⟩
        (by
          dsimp only [mkBfmtWsV4, mkV4GprSpec, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map,
            matchGprList, ProofLib.Arm64.V4.arm64V4Arch]
          rw [hsplit]
          refine Entails.trans (by sep_perm)
            (sepConj_mono_left _ (sepConj_mono_right _
              (pure_sepConj_intro_left
                ⟨rfl, by change pl.resolveTarget (.atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_354Atom.id 0) 0 = _; exact resolveTarget_atom_zero _ _, by decide, hfmtAl, hfmt24, hroBd⟩
                Entails.rfl))))
        (fun rets => bfmt_spqr_error_0_tail_post vt selfPtr fmtPtr dataPtr dq .versionMismatch rem
          lanon_ee2a7c9dd87421076c4efda6f1cccc03_354Atom bs hrem (by decide) hself24 hm trivial rets)
    | minimumVersion =>
      dsimp only [spqrErrorTag, spqrErrJtByte, ro, roOf] at *
      prog_steps
      apply ProofLib.Core.V5.wpTerm_switch_erased (A := ProofLib.Arm64.V4.arm64V4Arch)
        (idx := 8) (tgt := 16) (argVars := [73]) (vals := [.int .w64 fmtPtr]) rfl (by decide) rfl
      prog_steps
      refine ProofLib.V4.Tactics.wpTerm_tailCall_erased (A := ProofLib.Arm64.V4.arm64V4Arch)
        (spec := { mkBfmtWsV4 vt pl fmtPtr dataPtr rem lanon_ee2a7c9dd87421076c4efda6f1cccc03_355Atom with
          pre := fun a => ProofLib.Arm64.V4.allocaRes cliSpqrErrorFmt_l1.allocas ab ∗
            (mkBfmtWsV4 vt pl fmtPtr dataPtr rem lanon_ee2a7c9dd87421076c4efda6f1cccc03_355Atom).pre a })
        (F := ptsTo selfPtr dq bs ∗
          ptsTo (spqrErrSymAddr pl 0 + BitVec.zeroExtend 64 8#8) .discarded [176#8])
        ⟨rfl, rfl, lanon_ee2a7c9dd87421076c4efda6f1cccc03_355Atom, by decide, rfl⟩
        (by
          dsimp only [mkBfmtWsV4, mkV4GprSpec, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map,
            matchGprList, ProofLib.Arm64.V4.arm64V4Arch]
          rw [hsplit]
          refine Entails.trans (by sep_perm)
            (sepConj_mono_left _ (sepConj_mono_right _
              (pure_sepConj_intro_left
                ⟨rfl, by change pl.resolveTarget (.atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_355Atom.id 0) 0 = _; exact resolveTarget_atom_zero _ _, by decide, hfmtAl, hfmt24, hroBd⟩
                Entails.rfl))))
        (fun rets => bfmt_spqr_error_0_tail_post vt selfPtr fmtPtr dataPtr dq .minimumVersion rem
          lanon_ee2a7c9dd87421076c4efda6f1cccc03_355Atom bs hrem (by decide) hself24 hm trivial rets)
    | erroneousDataReceived =>
      dsimp only [spqrErrorTag, spqrErrJtByte, ro, roOf] at *
      prog_steps
      apply ProofLib.Core.V5.wpTerm_switch_erased (A := ProofLib.Arm64.V4.arm64V4Arch)
        (idx := 12) (tgt := 5) (argVars := [73]) (vals := [.int .w64 fmtPtr]) rfl (by decide) rfl
      prog_steps
      refine ProofLib.V4.Tactics.wpTerm_tailCall_erased (A := ProofLib.Arm64.V4.arm64V4Arch)
        (spec := { mkBfmtWsV4 vt pl fmtPtr dataPtr rem lanon_ee2a7c9dd87421076c4efda6f1cccc03_359Atom with
          pre := fun a => ProofLib.Arm64.V4.allocaRes cliSpqrErrorFmt_l1.allocas ab ∗
            (mkBfmtWsV4 vt pl fmtPtr dataPtr rem lanon_ee2a7c9dd87421076c4efda6f1cccc03_359Atom).pre a })
        (F := ptsTo selfPtr dq bs ∗
          ptsTo (spqrErrSymAddr pl 0 + BitVec.zeroExtend 64 12#8) .discarded [50#8])
        ⟨rfl, rfl, lanon_ee2a7c9dd87421076c4efda6f1cccc03_359Atom, by decide, rfl⟩
        (by
          dsimp only [mkBfmtWsV4, mkV4GprSpec, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map,
            matchGprList, ProofLib.Arm64.V4.arm64V4Arch]
          rw [hsplit]
          refine Entails.trans (by sep_perm)
            (sepConj_mono_left _ (sepConj_mono_right _
              (pure_sepConj_intro_left
                ⟨rfl, by change pl.resolveTarget (.atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_359Atom.id 0) 0 = _; exact resolveTarget_atom_zero _ _, by decide, hfmtAl, hfmt24, hroBd⟩
                Entails.rfl))))
        (fun rets => bfmt_spqr_error_0_tail_post vt selfPtr fmtPtr dataPtr dq .erroneousDataReceived rem
          lanon_ee2a7c9dd87421076c4efda6f1cccc03_359Atom bs hrem (by decide) hself24 hm trivial rets)
    | chainNotAvailable =>
      dsimp only [spqrErrorTag, spqrErrJtByte, ro, roOf] at *
      prog_steps
      apply ProofLib.Core.V5.wpTerm_switch_erased (A := ProofLib.Arm64.V4.arm64V4Arch)
        (idx := 15) (tgt := 8) (argVars := [73]) (vals := [.int .w64 fmtPtr]) rfl (by decide) rfl
      prog_steps
      refine ProofLib.V4.Tactics.wpTerm_tailCall_erased (A := ProofLib.Arm64.V4.arm64V4Arch)
        (spec := { mkBfmtWsV4 vt pl fmtPtr dataPtr rem lanon_ee2a7c9dd87421076c4efda6f1cccc03_362Atom with
          pre := fun a => ProofLib.Arm64.V4.allocaRes cliSpqrErrorFmt_l1.allocas ab ∗
            (mkBfmtWsV4 vt pl fmtPtr dataPtr rem lanon_ee2a7c9dd87421076c4efda6f1cccc03_362Atom).pre a })
        (F := ptsTo selfPtr dq bs ∗
          ptsTo (spqrErrSymAddr pl 0 + BitVec.zeroExtend 64 15#8) .discarded [84#8])
        ⟨rfl, rfl, lanon_ee2a7c9dd87421076c4efda6f1cccc03_362Atom, by decide, rfl⟩
        (by
          dsimp only [mkBfmtWsV4, mkV4GprSpec, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map,
            matchGprList, ProofLib.Arm64.V4.arm64V4Arch]
          rw [hsplit]
          refine Entails.trans (by sep_perm)
            (sepConj_mono_left _ (sepConj_mono_right _
              (pure_sepConj_intro_left
                ⟨rfl, by change pl.resolveTarget (.atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_362Atom.id 0) 0 = _; exact resolveTarget_atom_zero _ _, by decide, hfmtAl, hfmt24, hroBd⟩
                Entails.rfl))))
        (fun rets => bfmt_spqr_error_0_tail_post vt selfPtr fmtPtr dataPtr dq .chainNotAvailable rem
          lanon_ee2a7c9dd87421076c4efda6f1cccc03_362Atom bs hrem (by decide) hself24 hm trivial rets)
    | _ => cases hb
  rw [AbiCallOk.def_iff] at hAbi ⊢
  intro rb cap hsp hcap
  have hcap' : (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec cliSpqrErrorFmt_cc
      (cliSpqrErrorFmt_hints.frameSize + (368 + vt.stackNeed)) topSpec).stackNeed ≤ cap := by
    dsimp only [bfmtArgSpec] at hcap
    change 80 + (368 + vt.stackNeed) ≤ cap; omega
  have hReach := hAbi rb cap hsp hcap'
  refine Reaches.mono_pre (P' := ⌜(pl.atomAddr ro.id).toNat + ro.bytes.length ≤ 2 ^ 64⌝ ∗
    (ctx ∗
     ptsTo (pl.atomAddr spqrErrorFmtJtAtom.id + BitVec.ofNat 64 (spqrErrorTag err).toNat) .discarded
       [spqrErrJtByte err] ∗
     ptsTo (pl.atomAddr ro.id) .discarded ro.bytes ∗
     AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗
     (bfmtArgSpec vt (448 + vt.stackNeed) 71 (SpqrErrorOwn selfPtr dq err)
       selfPtr fmtPtr dataPtr rem).pre rb))
    (by
      have hdupJt : ctx ⊢ ctx ∗ ptsTo (pl.atomAddr spqrErrorFmtJtAtom.id + BitVec.ofNat 64 (spqrErrorTag err).toNat) .discarded
          [spqrErrJtByte err] :=
        Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ hjtSlice)
      refine Entails.trans (sepConj_mono_left _ hdupJt) ?_
      refine Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) ?_
      have hro_rel : ro.relocs = [] := by cases err <;> dsimp only [ro, roOf] <;> decide
      have hro_len : ro.bytes.length = ro.size := by cases err <;> dsimp only [ro, roOf] <;> decide
      refine roData_ctx_extract (hrel := hro_rel) (hlen := hro_len) hro fun hroBd => ?_
      exact pure_sepConj_intro_left hroBd (by sep_perm))
    (Reaches.pure_left fun hroBd => ?_)
  refine Reaches.conseq ?_ (fun _ => ?_) hReach
  · dsimp only [bfmtArgSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, topSpec]
    have hread : ProofLib.Arm64.V4.readCallConvArgs cliSpqrErrorFmt_cc rb =
        [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
    rw [hread]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜rb.x0 = selfPtr ∧ rb.x1 = fmtPtr⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_
    refine Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨by simp [hx0, hx1], hroBd⟩ Entails.rfl))))
  · refine sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' => ?_)
    dsimp only [bfmtArgSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, topSpec]
    have hread : ProofLib.Arm64.V4.readCallConvRets cliSpqrErrorFmt_cc rb' = [.int .w64 rb'.x0] := rfl
    rw [hread]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_))))
    refine AtomSep.sepExists_elim fun r0 => pure_sepConj_elim_left fun ⟨hEq, hr0⟩ => ?_
    injection hEq with hEq1; cases hEq1
    exact pure_sepConj_intro_left hr0 Entails.rfl

end LibsignalBinary.Proofs.Cli.LinkExtProtocol3b1
