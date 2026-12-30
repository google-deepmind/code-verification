/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Fmt.WritePrefix

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.V5Helpers
import VerifiedLibraries.RustStd.Proofs.Fmt.StrDisplayV4

/-!
# `core::fmt` String & `Formatter` Helpers (`VerifiedLibraries.RustStd.Proofs.Fmt.StrDisplay`)

ProofLib V4 verification of three core string-formatting entrypoints against the abstract
`FmtWriteVtable` contract:
1. `core::fmt::Formatter::write_str` and `<Formatter as Write>::write_str`
   (`rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom`, 3 insns): loads
   `(dataPtr, vtablePtr)` and tail-calls `vtable[3]` (`write_str`) for arbitrary `Formatter` flags.
2. `core::fmt::Formatter::pad`
   (`rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom`) on the unpadded fast path
   (`flags &&& 0x18000000#32 = 0#32`, neither width nor precision set): saves/restores the 80-byte
   frame and tail-calls `vtable[3]` (`write_str`).
3. `<str as core::fmt::Display>::fmt`
   (`rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom`, 5 insns): permutes
   `(strPtr, len, fmtPtr)` to `(fmtPtr, strPtr, len)` and tail-calls `Formatter::pad`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## Helper Lemmas -/

private theorem abiCallOk_intro_ctx {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec} {flavor : AbiFlavor}
    (h : AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed, pre := fun rb => ctx ∗ spec.pre rb, post := spec.post } flavor) :
    AbiCallOk onExit entry ctx spec flavor := by
  rw [AbiCallOk.def_iff] at h ⊢
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (h rb cap hsp hcap)
  dsimp only
  have hdup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
  exact Entails.trans (sepConj_mono_left _ hdup) (by sep_perm)

private theorem readSlice_fmt_0_8 (dataPtr vtablePtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16) :
    AtomSep.Pure.readSlice (formatterBytes dataPtr vtablePtr flags width prec) 0 8 =
      leBytes64 dataPtr := by
  rfl

private theorem readSlice_fmt_8_8 (dataPtr vtablePtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16) :
    AtomSep.Pure.readSlice (formatterBytes dataPtr vtablePtr flags width prec) 8 8 =
      leBytes64 vtablePtr := by
  rfl

private theorem formatterBytes_readSlice_16_4 (dataPtr vtablePtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16) :
    AtomSep.Pure.readSlice (formatterBytes dataPtr vtablePtr flags width prec) 16 4 =
      leBytes32 flags := by
  unfold formatterBytes AtomSep.Pure.readSlice
  have h1 : (leBytes64 dataPtr).length = 8 := by simp
  have h2 : (leBytes64 vtablePtr).length = 8 := by simp
  have h3 : (leBytes32 flags).length = 4 := by simp
  rw [List.drop_append, h1, show (16 : Nat) - 8 = 8 by rfl, List.drop_of_length_le (by omega),
    List.nil_append, List.drop_append, h2, Nat.sub_self, List.drop_of_length_le (by omega),
    List.nil_append, List.drop_zero,
    List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem wp_load_slice {envCtx : ProofLib.Arm64.V4.Arm64EnvCtx}
    {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : ProofLib.V4.MemW} {addrVar : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List ProofLib.V4.Val} {k : List ProofLib.V4.Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {F : SepProp}
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBound : off + w.bytes ≤ bs.length)
    (hCont : (ptsTo base dq bs ∗ F) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit rest
        (ProofLib.V4.Val.decodeLE w ((bs.drop off).take w.bytes) :: env) k) :
    (ptsTo base dq bs ∗ F) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit
        (.load w addrVar :: rest) env k :=
  ProofLib.Core.V5.wpOps_load_slice_erased (A := ProofLib.Arm64.V4.arm64V4Arch) hAddr hBound hCont

private theorem wp_load_pts {envCtx : ProofLib.Arm64.V4.Arm64EnvCtx}
    {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : ProofLib.V4.MemW} {addrVar : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List ProofLib.V4.Val} {k : List ProofLib.V4.Val → SepProp}
    {a : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {F : SepProp}
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = a)
    (hLen : bs.length = w.bytes)
    (hCont : (ptsTo a dq bs ∗ F) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit rest
        (ProofLib.V4.Val.decodeLE w bs :: env) k) :
    (ptsTo a dq bs ∗ F) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit
        (.load w addrVar :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := ProofLib.Arm64.V4.arm64V4Arch) hAddr hLen hCont

private def writeStrCbV4Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (dataPtr strPtr : BitVec 64) (sdq : Dfrac)
    (bs : List (BitVec 8)) (s : σ) : ProofLib.V4.V4CallSpec SepProp where
  cc := ccId_gpr 3 1
  pre args :=
    match args with
    | [.int .w64 dp, .int .w64 sp, .int .w64 sl] =>
        ⌜dp = dataPtr ∧ sp = strPtr ∧ sl = BitVec.ofNat 64 bs.length ∧
          strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsTo strPtr sdq bs ∗
        vt.recv dataPtr s false
    | _ => ⌜False⌝
  post _ rets :=
    match rets with
    | [.int .w64 r0] =>
        ptsTo strPtr sdq bs ∗
        ∃ₛ failed : Bool, ∃ₛ s' : σ,
          ⌜vt.onWrite s bs s' failed ∧
            r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
          vt.recv dataPtr s' failed
    | _ => ⌜False⌝

private theorem writeStrCb_fnSpecAt {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (dataPtr strPtr : BitVec 64) (sdq : Dfrac)
    (bs : List (BitVec 8)) (s : σ) {sig : AtomSep.ABI.V2.CallSig}
    (hSig : ProofLib.Arm64.V4.callConvToCallSig? cc3_1
      vt.stackNeed .sysv = some sig) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit vt.writeStrFn
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig (writeStrCbV4Spec vt dataPtr strPtr sdq bs s)) := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges in
  refine fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := vt.stackNeed) hSig
    (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) (vt.hwrite_str dataPtr strPtr sdq bs s)
  · change (⌜rb.x0 = dataPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
        strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false) ⊢ _
    exact Entails.refl _
  · change (ptsTo strPtr sdq bs ∗ ∃ₛ failed s',
        ⌜vt.onWrite s bs s' failed ∧ rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
        vt.recv dataPtr s' failed) ⊢ _
    exact Entails.refl _

/-! ## 1. `core::fmt::Formatter::write_str` & `<Formatter as Write>::write_str` -/

/-- AAPCS64 contract for `core::fmt::Formatter::write_str` (and `<Formatter as Write>::write_str`).
    Reads `(dataPtr, vtablePtr)` from `fmtPtr`, dispatches to `vt.writeStrFn` via `vtable[3]`,
    and preserves both the `Formatter` and the input byte slice for arbitrary `flags/width/prec`. -/
@[expose] def formatterWriteStrSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (s : σ) : AbiSpec where
  stackNeed := vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧
      rb.x1 = strPtr ∧
      rb.x2 = BitVec.ofNat 64 bs.length ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ptsTo strPtr sdq bs ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ptsTo strPtr sdq bs ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s bs s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames formatterWriteStrSpec

/-- Atom-level V4 verification of `core::fmt::Formatter::write_str`. -/
theorem formatter_write_str_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (s : σ)
    (hcode : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom.id)
      ctx
      (formatterWriteStrSpec vt fmtPtr dataPtr fdq flags width prec strPtr sdq bs s) := by
  open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5 in
  let cbSpec := writeStrCbV4Spec vt dataPtr strPtr sdq bs s
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun _ _ _ => False
      callsInd := fun fnPtr cc sp => fnPtr = vt.writeStrFn ∧ cc = ccId_gpr 3 1 ∧ sp = cbSpec }
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        match args with
        | [.int .w64 fp, .int .w64 sp, .int .w64 sl] =>
            ctx ∗
            ⌜fp = fmtPtr ∧ sp = strPtr ∧ sl = BitVec.ofNat 64 bs.length ∧
              fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
              strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            ptsTo strPtr sdq bs ∗
            vt.recv dataPtr s false
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 r0] =>
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            ptsTo strPtr sdq bs ∗
            ∃ₛ failed : Bool, ∃ₛ s' : σ,
              ⌜vt.onWrite s bs s' failed ∧
                r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
              vt.recv dataPtr s' failed
        | _ => ⌜False⌝ }
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom.id)
      ctx envCtx cc3_1 vt.stackNeed .sysv formatterWriteStr_l2 := by
    simpa [Nat.zero_add] using formatterWriteStr_lower_l2 (onExit := onExit) pl ctx envCtx
      vt.stackNeed hcode (fun sig fnPtr sp hSig hInd => by
        rcases hInd with ⟨rfl, _, rfl⟩
        exact writeStrCb_fnSpecAt vt dataPtr strPtr sdq bs s hSig)
  refine abiCallOk_intro_ctx ?_
  refine abiCallOk_of_v4_noTpidr_noAllocas (envCtx := envCtx) (cc := cc3_1)
    (stackNeed := vt.stackNeed) (fn := formatterWriteStr_l2) (v4Spec := v4Spec)
    rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro args ab
  dsimp only [v4Spec, wpFnTerm]
  split
  · rename_i fp sp sl
    refine Entails.trans (Q := ⌜fp = fmtPtr ∧ sp = strPtr ∧ sl = BitVec.ofNat 64 bs.length ∧
        fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        (ctx ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false)) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hfp, hsp, hsl, hfa, hfb, hsb⟩ => ?_
    rw [hfp, hsp, hsl]
    let fmtBs := formatterBytes dataPtr vt.vtablePtr flags width prec
    let vtBs := leBytes64 vt.writeStrFn
    refine Entails.trans (sepConj_mono_left _ vt.hvtable_slot) ?_
    refine Entails.trans (by sep_perm :
        ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗ ptsTo fmtPtr fdq fmtBs ∗
          ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false ⊢
        ptsTo fmtPtr fdq fmtBs ∗
          (ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗ ptsTo strPtr sdq bs ∗
            vt.recv dataPtr s false)) ?_
    wp_erased_enter
    refine wp_load_slice (base := fmtPtr) (off := 0)
      (by simp [envGet]) (by simp [fmtBs, MemW.bytes]) ?_
    rw [show (fmtBs.drop 0).take 8 = leBytes64 dataPtr from readSlice_fmt_0_8 _ _ _ _ _,
      val_decodeLE_leBytes64]
    wp_erased_pure
    refine wp_load_slice (base := fmtPtr) (off := 8)
      rfl (by simp [fmtBs, MemW.bytes]) ?_
    rw [show (fmtBs.drop 8).take 8 = leBytes64 vt.vtablePtr from readSlice_fmt_8_8 _ _ _ _ _,
      val_decodeLE_leBytes64]
    wp_erased_pure
    refine Entails.trans (by sep_perm :
        ptsTo fmtPtr fdq fmtBs ∗
          (ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗ ptsTo strPtr sdq bs ∗
            vt.recv dataPtr s false) ⊢
        ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗
          (ptsTo fmtPtr fdq fmtBs ∗ ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false)) ?_
    refine wp_load_pts (a := vt.vtablePtr + 0x18#64)
      (by simp [envGet]) (by simp [vtBs, MemW.bytes]) ?_
    rw [val_decodeLE_leBytes64]
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_tailCallInd_mid (A := arm64V4Arch) (spec := cbSpec)
      (F := ptsTo fmtPtr fdq fmtBs) (by simp [envGet]; exact ⟨rfl, rfl, rfl⟩) ?_ ?_
    · dsimp only [cbSpec, writeStrCbV4Spec, envGetList, envGet]
      simp only [arm64V4Arch_logic_sepConj]
      refine Entails.trans (Q := (ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false) ∗ ptsTo fmtPtr fdq fmtBs)
        (Entails.trans (by sep_perm : _ ⊢ ((ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false) ∗ ptsTo fmtPtr fdq fmtBs) ∗
          ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs) (sepConj_elim_left _ _)) ?_
      exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hsb⟩ (Entails.refl _))
    · intro retVals
      simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
      dsimp only [cbSpec, writeStrCbV4Spec]
      split
      · sep_perm
      · exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
  · exact pure_elim False.elim

#derive_fn_specs sym "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_str"
  from formatter_write_str_atom_ok as formatter_write_str_sym_ok

#derive_fn_specs sym "_RNvXsb_NtCs2kXltWtc1W_4core3fmtNtB5_9FormatterNtB5_5Write9write_str"
  from formatter_write_str_atom_ok as formatter_as_write_write_str_sym_ok

/-! ## 2. `core::fmt::Formatter::pad` (Unpadded Fast Path) -/

/-- AAPCS64 contract for `core::fmt::Formatter::pad` on the unpadded fast path
    (`flags &&& 0x18000000#32 = 0#32`, i.e., neither `WIDTH` nor `PRECISION` flag is set). -/
@[expose] def formatterPadUnpaddedSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (s : σ) : AbiSpec where
  stackNeed := Nat.max 80 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧
      rb.x1 = strPtr ∧
      rb.x2 = BitVec.ofNat 64 bs.length ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      flags &&& 0x18000000#32 = 0#32⌝ ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ptsTo strPtr sdq bs ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ptsTo strPtr sdq bs ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s bs s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames formatterPadUnpaddedSpec

/-- Atom-level V4 verification of `core::fmt::Formatter::pad` on the unpadded fast path. -/
theorem formatter_pad_unpadded_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (s : σ)
    (hcode : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom.id)
      ctx
      (formatterPadUnpaddedSpec vt fmtPtr dataPtr fdq flags width prec strPtr sdq bs s) := by
  open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5 in
  let cbSpec := writeStrCbV4Spec vt dataPtr strPtr sdq bs s
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun _ _ _ => False
      callsInd := fun fnPtr cc sp => fnPtr = vt.writeStrFn ∧ cc = ccId_gpr 3 1 ∧ sp = cbSpec }
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        match args with
        | [.int .w64 fp, .int .w64 sp, .int .w64 sl] =>
            ctx ∗
            ⌜fp = fmtPtr ∧ sp = strPtr ∧ sl = BitVec.ofNat 64 bs.length ∧
              fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
              strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ flags &&& 0x18000000#32 = 0#32⌝ ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            ptsTo strPtr sdq bs ∗
            vt.recv dataPtr s false
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 r0] =>
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            ptsTo strPtr sdq bs ∗
            ∃ₛ failed : Bool, ∃ₛ s' : σ,
              ⌜vt.onWrite s bs s' failed ∧
                r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
              vt.recv dataPtr s' failed
        | _ => ⌜False⌝ }
  have hLower := formatterPad_lower_l2 (onExit := onExit) pl ctx envCtx vt.stackNeed hcode
    (fun sig fnPtr sp hSig hInd => by
      rcases hInd with ⟨rfl, _, rfl⟩
      exact writeStrCb_fnSpecAt vt dataPtr strPtr sdq bs s hSig)
  refine abiCallOk_intro_ctx ?_
  refine abiCallOk_of_v4_noTpidr_noAllocas (envCtx := envCtx) (cc := cc3_1)
    (stackNeed := 80 + (vt.stackNeed - 80)) (fn := formatterPad_l2) (v4Spec := v4Spec)
    rfl
    (by change 80 + (vt.stackNeed - 80) ≤ Nat.max 80 vt.stackNeed; simp only [Nat.max_def]; split <;> omega)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro args ab
  dsimp only [v4Spec, wpFnTerm]
  split
  · rename_i fp sp sl
    refine Entails.trans (Q := ⌜fp = fmtPtr ∧ sp = strPtr ∧ sl = BitVec.ofNat 64 bs.length ∧
        fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
        flags &&& 0x18000000#32 = 0#32⌝ ∗
        (ctx ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false)) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hfp, hsp, hsl, hfa, hfb, hsb, hfl⟩ => ?_
    rw [hfp, hsp, hsl]
    let fmtBs := formatterBytes dataPtr vt.vtablePtr flags width prec
    let vtBs := leBytes64 vt.writeStrFn
    refine Entails.trans (sepConj_mono_left _ vt.hvtable_slot) ?_
    refine Entails.trans (by sep_perm :
        ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗ ptsTo fmtPtr fdq fmtBs ∗
          ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false ⊢
        ptsTo fmtPtr fdq fmtBs ∗
          (ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗ ptsTo strPtr sdq bs ∗
            vt.recv dataPtr s false)) ?_
    -- Block 0: load flags at fmtPtr + 16, check (flags &&& 0x18000000) == 0 -> block 2
    wp_erased_enter; wp_erased_pure
    refine wp_load_slice (base := fmtPtr) (off := 16)
      (by simp [envGet]) (by simp [fmtBs, MemW.bytes]) ?_
    rw [show (fmtBs.drop 16).take 4 = leBytes32 flags from formatterBytes_readSlice_16_4 _ _ _ _ _,
      val_decodeLE_leBytes32]
    wp_erased_pure
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_condBr_true_erased (A := arm64V4Arch)
      (by simp [envGet, Val.asBool, hfl]) ?_
    simp only [envGetList, BitVec.zero_or]
    -- Block 2: load dataPtr, vtablePtr, writeStrFn, tailCallInd
    wp_erased_enter
    refine wp_load_slice (base := fmtPtr) (off := 0)
      (by simp [envGet]) (by simp [fmtBs, MemW.bytes]) ?_
    rw [show (fmtBs.drop 0).take 8 = leBytes64 dataPtr from readSlice_fmt_0_8 _ _ _ _ _,
      val_decodeLE_leBytes64]
    wp_erased_pure
    refine wp_load_slice (base := fmtPtr) (off := 8)
      rfl (by simp [fmtBs, MemW.bytes]) ?_
    rw [show (fmtBs.drop 8).take 8 = leBytes64 vt.vtablePtr from readSlice_fmt_8_8 _ _ _ _ _,
      val_decodeLE_leBytes64]
    wp_erased_pure
    refine Entails.trans (by sep_perm :
        ptsTo fmtPtr fdq fmtBs ∗
          (ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗ ptsTo strPtr sdq bs ∗
            vt.recv dataPtr s false) ⊢
        ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗
          (ptsTo fmtPtr fdq fmtBs ∗ ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false)) ?_
    refine wp_load_pts (a := vt.vtablePtr + 0x18#64)
      (by simp [envGet]) (by simp [vtBs, MemW.bytes]) ?_
    rw [val_decodeLE_leBytes64]
    wp_erased_pure
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_tailCallInd_mid (A := arm64V4Arch) (spec := cbSpec)
      (F := ptsTo fmtPtr fdq fmtBs) (by simp [envGet]; exact ⟨rfl, rfl, rfl⟩) ?_ ?_
    · dsimp only [cbSpec, writeStrCbV4Spec, envGetList, envGet]
      simp only [arm64V4Arch_logic_sepConj, BitVec.zero_or]
      refine Entails.trans (Q := (ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false) ∗ ptsTo fmtPtr fdq fmtBs)
        (Entails.trans (by sep_perm : _ ⊢ ((ptsTo strPtr sdq bs ∗ vt.recv dataPtr s false) ∗ ptsTo fmtPtr fdq fmtBs) ∗
          ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs) (sepConj_elim_left _ _)) ?_
      exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hsb⟩ (Entails.refl _))
    · intro retVals
      simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
      dsimp only [cbSpec, writeStrCbV4Spec]
      split
      · sep_perm
      · exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
  · exact pure_elim False.elim

#derive_fn_specs sym "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad"
  from formatter_pad_unpadded_atom_ok as formatter_pad_unpadded_sym_ok

/-! ## 3. `<str as core::fmt::Display>::fmt` -/

/-- AAPCS64 contract for `<str as core::fmt::Display>::fmt` on an unpadded `Formatter`
    (`flags &&& 0x18000000#32 = 0#32`). Takes `(&str, &mut Formatter)` in `(x0, x1, x2)` and
    tail-calls `Formatter::pad`. -/
@[expose] def strDisplaySpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16)
    (s : σ) : AbiSpec where
  stackNeed := Nat.max 80 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = strPtr ∧
      rb.x1 = BitVec.ofNat 64 bs.length ∧
      rb.x2 = fmtPtr ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      flags &&& 0x18000000#32 = 0#32⌝ ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ptsTo strPtr sdq bs ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ptsTo strPtr sdq bs ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s bs s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames strDisplaySpec

/-- Atom-level V4 verification of `<str as core::fmt::Display>::fmt`. -/
theorem str_display_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16)
    (s : σ)
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom pl)
    (hven_pad : pl.veneerAt
      rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom.id 0x10 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom.id)
      ctx
      (strDisplaySpec vt strPtr sdq bs fmtPtr dataPtr fdq flags width prec s) := by
  open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5 in
  let padV4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        match args with
        | [.int .w64 fp, .int .w64 sp, .int .w64 sl] =>
            ⌜fp = fmtPtr ∧ sp = strPtr ∧ sl = BitVec.ofNat 64 bs.length ∧
              fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
              strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ flags &&& 0x18000000#32 = 0#32⌝ ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            ptsTo strPtr sdq bs ∗
            vt.recv dataPtr s false
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 r0] =>
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            ptsTo strPtr sdq bs ∗
            ∃ₛ failed : Bool, ∃ₛ s' : σ,
              ⌜vt.onWrite s bs s' failed ∧
                r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
              vt.recv dataPtr s' failed
        | _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc sp => sym = 0 ∧ cc = ccId_gpr 3 1 ∧ sp = padV4Spec
      callsInd := fun _ _ _ => False }
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        match args with
        | [.int .w64 sp, .int .w64 sl, .int .w64 fp] =>
            ⌜sp = strPtr ∧ sl = BitVec.ofNat 64 bs.length ∧ fp = fmtPtr ∧
              fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
              strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ flags &&& 0x18000000#32 = 0#32⌝ ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            ptsTo strPtr sdq bs ∗
            vt.recv dataPtr s false
        | _ => ⌜False⌝
      post := padV4Spec.post }
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom.id)
      ctx envCtx cc3_1 (Nat.max 80 vt.stackNeed) .sysv strDisplay_l2 := by
    simpa [Nat.zero_add] using strDisplay_lower_l2 (onExit := onExit) pl ctx envCtx
      (Nat.max 80 vt.stackNeed) hcode_disp hven_pad (fun sig sp hSig hCall => by
        rcases hCall with ⟨_, _, rfl⟩
        refine ⟨rfl, ?_⟩
        have hPad := formatter_pad_unpadded_sym_ok ctx hsym_pad vt fmtPtr dataPtr fdq flags width
          prec strPtr sdq bs s hcode_pad
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
          fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := Nat.max 80 vt.stackNeed) hSig
            (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hPad)
  refine abiCallOk_of_v4_noTpidr_noAllocas (envCtx := envCtx) (cc := cc3_1)
    (stackNeed := Nat.max 80 vt.stackNeed) (fn := strDisplay_l2) (v4Spec := v4Spec)
    rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro args ab
  dsimp only [v4Spec, wpFnTerm]
  split
  · rename_i sp sl fp
    refine pure_sepConj_elim_left fun ⟨hsp, hsl, hfp, hfa, hfb, hsb, hfl⟩ => ?_
    rw [hsp, hsl, hfp]
    wp_erased_enter; wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_tailCall_erased (A := arm64V4Arch) (spec := padV4Spec) (F := emp)
      ⟨rfl, rfl, rfl⟩ ?_ ?_
    · dsimp only [padV4Spec, envGetList, envGet]
      simp only [arm64V4Arch_logic_sepConj, BitVec.zero_or, sepConj_emp]
      exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, hfa, hfb, hsb, hfl⟩ (Entails.refl _)
    · intro retVals
      simp only [arm64V4Arch_logic_sepConj, sepConj_emp]
      exact Entails.refl _
  · exact pure_elim False.elim

#derive_fn_specs sym "_RNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmt"
  from str_display_atom_ok as str_display_sym_ok

end VerifiedLibraries.RustStd

end
