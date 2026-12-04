/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstDecode1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstDecode2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Cli.ParseProstVarint
import LibsignalBinary.Proofs.Cli.ParseProstSkip1
import LibsignalBinary.Proofs.Cli.ParseProstSkip
import LibsignalBinary.Proofs.Cli.ParseProstDecode1

/-!
# `SignedPreKeyRecordStructure::decode` Tags `1, 5` & `skip_field` (`Cli.ParseProstDecode2`)

Proves field tags `1` (`uint32`), `5` (`fixed64`), and unknown-tag `skip_field` of
`<SignedPreKeyRecordStructure as prost::Message>::decode` (`206i`) for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseProstDecode2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn Reaches
  pure_sepConj_intro_left ptsTo_append ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MMAP_THRESHOLD mallocPhysCost mallocSlotsCost
)
open CryptoVerification.LibsignalProtoCodec (
  WireType recursionLimit decodeVarint skipField mergeUint32
)
open CryptoVerification.RecordCodecs (
  decodeFieldsLoop skipUnknown le64 mergeFixed64 SignedPreKeyRecordStructure
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProstKindNonOwning)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  CliParsePlacement CliParseLoadedCtx CliParseExtDeps
)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (
  CliProstBufCursorOwn
  cliProstDecodeErr0Own_of_inner cliProstDecodeErr0Own_peek_nz
  cliProstDecodeVarintSpec_frameX16 cliProstDecodeVarintSpec_frameX30
  prostKindNonOwning_of_word ptsToU64_pair_eq reaches_perm_from_2nd
  bv64_ofNat_sub cursor_advance_bound decodeVarintAux_suffix
)
open LibsignalBinary.Proofs.Cli.ParseProstVarint (cli_prost_decode_varint_atom_ok)
open LibsignalBinary.Proofs.Cli.ParseProstSkip1 (
  cliProstSkipFieldSpec_frameX16 cliProstSkipFieldSpec_frameX30
  drop_chain suffix_of_drop_k skipField_some_suffix cursor_chain_ptr
)
open LibsignalBinary.Proofs.Cli.ParseProstSkip (cli_prost_skip_field_atom_ok)
open LibsignalBinary.Proofs.Cli.ParseProstDecode1a (
  cliSignedPreKeyDecodeAtom spkDecodeSubStack spkDecodeSubStack_bounds
  spkLoopPhys spkLoopSlots leBytes64_le64 prostDecodeErrorBox4_of_err0
  SpkSavedRegs spkSavedRegs_step spkSavedRegs_after_call
  SpkSavedArea SpkFieldsStackOwn SpkDecodePost
  spk_sub224_bound spk_off_eq spk_reaches_materialize_any
)
open LibsignalBinary.Proofs.Cli.StoresDefs (spkDecodeSteps)
open LibsignalBinary.Proofs.Cli.ParseProstDecode1 (
  spk_epilogue_err_at_290 spk_push_err_at_288
)
open LibsignalBinary.Proofs.Cli.ParseProstDecode2a (
  SpkLoopIH uninit48_split_8_40 uninit56_of_8_48
  reaches_forget_any spk_step1_budget
  forget_cursor_and_slice spk_after_field_at_5c spk_from_and_push_at_260
)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_5Atom
  lanon_003f00a79e91920624d59726495b7b90_6Atom
)

attribute [local simp]
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  cliProstDecodeVarintSpec_frameX16 cliProstDecodeVarintSpec_frameX30
  cliProstSkipFieldSpec_frameX16 cliProstSkipFieldSpec_frameX30

attribute [local irreducible] spkDecodeSubStack

theorem reaches_push_front {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A ctx : SepProp} {r : MachineRegs} {rest : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn r ∗ A ∗ rest) post) :
    Reaches onExit pc (A ∗ ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) h

theorem reaches_push_front2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A1 A2 ctx : SepProp} {r : MachineRegs} {rest : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn r ∗ A1 ∗ A2 ∗ rest) post) :
    Reaches onExit pc (A1 ∗ A2 ∗ ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) h

theorem reaches_push_front3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A1 A2 A3 ctx : SepProp} {r : MachineRegs} {rest : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn r ∗ A1 ∗ A2 ∗ A3 ∗ rest) post) :
    Reaches onExit pc (A1 ∗ A2 ∗ A3 ∗ ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) h

theorem reaches_push_front4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A1 A2 A3 A4 ctx : SepProp} {r : MachineRegs} {rest : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn r ∗ A1 ∗ A2 ∗ A3 ∗ A4 ∗ rest) post) :
    Reaches onExit pc (A1 ∗ A2 ∗ A3 ∗ A4 ∗ ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) h

theorem reaches_push_front5 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A1 A2 A3 A4 A5 ctx : SepProp} {r : MachineRegs} {rest : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn r ∗ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ rest) post) :
    Reaches onExit pc (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) h

theorem reaches_push_front6 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A1 A2 A3 A4 A5 A6 ctx : SepProp} {r : MachineRegs} {rest : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn r ∗ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ rest) post) :
    Reaches onExit pc (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) h

private theorem uninit48_split_8_1_1_38 (sp0 : BitVec 64) :
    ptsToUninit (sp0 + 112#64) 48 =
      (ptsToUninit (sp0 + 112#64) 8 ∗
       ptsToUninit (sp0 + 120#64) 1 ∗
       ptsToUninit (sp0 + 121#64) 1 ∗
       ptsToUninit (sp0 + 122#64) 38) := by
  have h1 := ptsToUninit_add (addr := sp0 + 112#64) (m := 8) (n := 40) (by decide)
  have h2 := ptsToUninit_add (addr := sp0 + 120#64) (m := 1) (n := 39) (by decide)
  have h3 := ptsToUninit_add (addr := sp0 + 121#64) (m := 1) (n := 38) (by decide)
  rw [show (sp0 + 112#64) + 8#64 = sp0 + 120#64 by bv_omega] at h1
  rw [show (sp0 + 120#64) + 1#64 = sp0 + 121#64 by bv_omega] at h2
  rw [show (sp0 + 121#64) + 1#64 = sp0 + 122#64 by bv_omega] at h3
  rw [h1, h2, h3]

set_option maxHeartbeats 400000 in
theorem spk_branch_tag1_at_114 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (wt : WireType) (slicePtr : BitVec 64)
    (rec : SignedPreKeyRecordStructure) (opt : Option SignedPreKeyRecordStructure)
    (dqSlice : Dfrac) (bs rest : List (BitVec 8))
    (curLen curSteps paCur saCur physOut slotsOut : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat)
    (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64) (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs_cap : bs.length ≤ FILE_CAP)
    (hrest_lt : rest.length < curLen) (hrest_le : rest.length ≤ bs.length)
    (hrest_drop : rest = bs.drop (bs.length - rest.length))
    (hopt_step : match SignedPreKeyRecordStructure.mergeField rec 1 wt rest with
      | none => opt = none
      | some (rec', nextBs) =>
        opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField nextBs.length rec' nextBs ∧
          spkDecodeSteps nextBs.length rec' nextBs + 1 ≤ curSteps)
    (hpa_cur : spkLoopPhys curSteps ≤ paCur) (hsa_cur : spkLoopSlots curSteps ≤ saCur)
    (hpa_rem : physOut ≤ paCur - spkLoopPhys curSteps)
    (hsa_rem : slotsOut ≤ saCur - spkLoopSlots curSteps)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m)
    (ih : SpkLoopIH ctx m slicePtr dqSlice bs opt curLen physOut slotsOut rb)
    (hs : SpkSavedRegs rb r) (hx0_wt : r.x0 = BitVec.ofNat 64 wt.toNat) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x114#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
        CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
        ptsToUninit (rb.sp - 224#64 + 112#64) 48 ∗
        ptsToUninit rb.x0 88 ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hsp0_224 := spk_sub224_bound hsp224
  have hv11c := hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x11c
  have hv1e4 := hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x1e4
  have hdv_stack : 160 + m.mallocStackNeed ≤ spkDecodeSubStack m := by
    have h := (spkDecodeSubStack_bounds m).2.2.1; omega
  have hfrom_stack : 32 + m.mallocStackNeed ≤ spkDecodeSubStack m :=
    (spkDecodeSubStack_bounds m).2.2.2.1
  rcases spk_off_eq (rb.sp - 224#64) with
    ⟨hoff56, hoff48, hoff40, hoff39, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only [SpkSavedArea, SpkFieldsStackOwn]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1; have hx24_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x0 := BitVec.ofNat 64 wt.toNat, x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx24_r hx0_wt
    subst hsp_r hx29_r hx19_r hx24_r hx0_wt; rfl]
  sym_branch hcbnz_wt
  · have hwt_ne : wt ≠ .varint := by
      intro heq; subst heq; simp [WireType.toNat] at hcbnz_wt
    have hopt_none : opt = none := by
      dsimp only [SignedPreKeyRecordStructure.mergeField, mergeUint32] at hopt_step
      simp [hwt_ne] at hopt_step; exact hopt_step
    sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
    refine forget_cursor_and_slice (rb.sp - 224#64) _ _ (by sep_frame; exact Entails.rfl) ?_
    rw [uninit48_split_8_1_1_38 (rb.sp - 224#64)]
    sym_steps to 0x1e4
    refine spk_reaches_materialize_any (rb.sp - 224#64 + 122#64) 38 (by sep_frame; exact Entails.rfl)
      fun pad38 hpad38 => ?_
    have h112_bd : (rb.sp - 224#64 + 112#64).toNat + 48 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 112 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 112 < 2 ^ 64)]; omega
    let bActual := (BitVec.ofNat 64 wt.toNat).truncate 8
    let kindBs := leBytes64 0x8000000000000006#64 ++ ([bActual] ++ ([0#8] ++ pad38))
    have hcomb1 : (ptsTo (rb.sp - 224#64 + 121#64) .full [0#8] ∗
        ptsTo (rb.sp - 224#64 + 122#64) .full pad38) =
        ptsTo (rb.sp - 224#64 + 121#64) .full ([0#8] ++ pad38) := by
      have h := ptsTo_append (addr := rb.sp - 224#64 + 121#64) (dq := .full)
        (bs1 := [0#8]) (bs2 := pad38) (by simp [hpad38])
      rw [show ([0#8] : List (BitVec 8)).length = 1 from rfl,
        show (rb.sp - 224#64 + 121#64) + 1#64 = rb.sp - 224#64 + 122#64 by bv_omega] at h
      exact h.symm
    have hcomb2 : (ptsTo (rb.sp - 224#64 + 120#64) .full [bActual] ∗
        ptsTo (rb.sp - 224#64 + 121#64) .full ([0#8] ++ pad38)) =
        ptsTo (rb.sp - 224#64 + 120#64) .full ([bActual] ++ ([0#8] ++ pad38)) := by
      have h := ptsTo_append (addr := rb.sp - 224#64 + 120#64) (dq := .full)
        (bs1 := [bActual]) (bs2 := [0#8] ++ pad38) (by simp [hpad38])
      rw [show ([bActual] : List (BitVec 8)).length = 1 from rfl,
        show (rb.sp - 224#64 + 120#64) + 1#64 = rb.sp - 224#64 + 121#64 by bv_omega] at h
      exact h.symm
    have hcomb3 : (ptsTo (rb.sp - 224#64 + 112#64) .full (leBytes64 0x8000000000000006#64) ∗
        ptsTo (rb.sp - 224#64 + 120#64) .full ([bActual] ++ ([0#8] ++ pad38))) =
        ptsTo (rb.sp - 224#64 + 112#64) .full kindBs := by
      have h := ptsTo_append (addr := rb.sp - 224#64 + 112#64) (dq := .full)
        (bs1 := leBytes64 0x8000000000000006#64) (bs2 := [bActual] ++ ([0#8] ++ pad38))
        (by simp [leBytes64, hpad38])
      rw [show (leBytes64 0x8000000000000006#64).length = 8 by simp,
        show (rb.sp - 224#64 + 112#64) + 8#64 = rb.sp - 224#64 + 120#64 by bv_omega] at h
      exact h.symm
    sep_rw [Entails.of_eq hcomb1]; sep_rw [Entails.of_eq hcomb2]; sep_rw [Entails.of_eq hcomb3]
    rcases spk_step1_budget hpa_cur hsa_cur hpa_rem hsa_rem with
      ⟨_, _, _, _, hpa72, hsa72, hpa_p1, hsa_p1, hpa_p2, hsa_p2, _, _, _⟩
    have hkind_len : kindBs.length = 48 := by simp [kindBs, leBytes64, hpad38]
    sym_call (hext.wire.prost_err_from_ok (rb.sp - 224#64 + 112#64) .full kindBs paCur saCur)
    have hcs_f : CalleeSavedPreserved _ _ := ‹_›
    have hs_f := spkSavedRegs_after_call hs hcs_f
    sym_bind_regs rFrom
    have hkind_ok : ProstKindNonOwning kindBs :=
      prostKindNonOwning_of_word ([bActual] ++ ([0#8] ++ pad38)) (by simp [hpad38]) (k := 6) (by decide) rfl
    sep_rw [cliProstDecodeErr0Own_of_inner m.Block rFrom.x0 kindBs hkind_ok]
    refine reaches_forget_any (rb.sp - 224#64 + 112#64) kindBs 48 hkind_ok.1
      (by sep_frame; exact Entails.rfl) ?_
    rw [uninit48_split_8_40 (rb.sp - 224#64) hsp0_224]
    sym_steps to 0x288
    apply reaches_perm_from_2nd
    · exact spk_push_err_at_288 m rFrom.x0
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_5Atom.id)
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_6Atom.id) 2#64 slicePtr
        rec opt dqSlice bs (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72) physOut slotsOut
        rb hsp hsp224 hsret_bd hopt_none hpa_p1 hsa_p1 hpa_p2 hsa_p2
        hpl hcode hext (spkSavedRegs_step hs_f) hoff48 rfl rfl rfl rfl
    · unfold SpkSavedArea SpkFieldsStackOwn ptsToU64; sep_frame
  · have hwt_eq : wt = .varint := by
      cases wt <;> first | rfl | (simp [WireType.toNat] at hcbnz_wt)
    subst hwt_eq
    rcases spk_step1_budget hpa_cur hsa_cur hpa_rem hsa_rem with
      ⟨_, _, _, _, hpa72, hsa72, hpa_p1, hsa_p1, hpa_p2, hsa_p2, _, _, hnext_bud⟩
    have hsplit_bs : ptsTo slicePtr dqSlice bs =
        (ptsTo slicePtr dqSlice (bs.take (bs.length - rest.length)) ∗
         ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rest) :=
      LibsignalBinary.Proofs.Cli.ParseProstSkip1.ptsTo_split_at_drop (dq := dqSlice) hslice_bd hrest_le hrest_drop
    rw [hsplit_bs]
    sym_steps to 0x11c
    have hr64 : rest.length < 2 ^ 64 := by unfold FILE_CAP at hbs_cap; omega
    sym_call (cli_prost_decode_varint_atom_ok m (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
      (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rest paCur saCur hr64
      hpl hctx hext)
    have hcs_dv : CalleeSavedPreserved _ _ := ‹_›
    have hs_dv := spkSavedRegs_after_call hs hcs_dv
    cases hdv : decodeVarint rest with
    | some p =>
      rcases p with ⟨val, nextBs⟩
      dsimp only []
      sep_rw [Entails.of_eq hsplit_bs.symm]
      dsimp only [SignedPreKeyRecordStructure.mergeField, mergeUint32] at hopt_step
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, hdv, Option.map_some] at hopt_step
      obtain ⟨k, hkpos, hkle, hndrop⟩ := decodeVarintAux_suffix rest 0 0 val nextBs hdv
      have hsuf := suffix_of_drop_k hkle hndrop
      obtain ⟨hn_le_bs, hn_drop_bs⟩ := drop_chain hrest_le hrest_drop hsuf.1 hsuf.2
      sym_open_inv as ⟨hx0_0, hx1_val⟩
      rw [hx1_val, show bs.length - rest.length + (rest.length - nextBs.length) = bs.length - nextBs.length by omega]
      sym_branch htbz
      · sym_steps to 0x5c
        have hn_lt_rest : nextBs.length < rest.length := by
          rw [hndrop, List.length_drop]; omega
        rcases hnext_bud _ (Nat.le_of_succ_le hopt_step.2) with ⟨hpa_n, hsa_n, hpa_rn, hsa_rn⟩
        apply reaches_perm_from_2nd
        · exact spk_after_field_at_5c m slicePtr { rec with id := val.setWidth 32 } opt
            dqSlice bs nextBs curLen paCur saCur physOut slotsOut
            rb hsp hsp224 hsret_bd hbs_cap (by omega) hn_le_bs hn_drop_bs hopt_step.1
            hpa_n hsa_n hpa_rn hsa_rn hcode ih (spkSavedRegs_step hs_dv)
        · unfold SpkSavedArea SpkFieldsStackOwn ptsToU32; sep_frame
      · exfalso; rw [hx0_0] at htbz; cases htbz
    | none =>
      sym_bind_regs rDv
      dsimp only []
      sep_rw [Entails.of_eq hsplit_bs.symm]
      dsimp only [SignedPreKeyRecordStructure.mergeField, mergeUint32] at hopt_step
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, hdv, Option.map_none] at hopt_step
      sym_open_inv as ⟨hx0_1⟩
      have hpeek := cliProstDecodeErr0Own_peek_nz m.Block rDv.x1
      refine Reaches.mono_pre (by sep_rw [hpeek]; exact Entails.rfl) ?_
      sym_open_inv as ⟨herr_nz⟩
      sym_branch htbz
      · exfalso; rw [hx0_1] at htbz; cases htbz
      · sym_branch hcbz_x1
        · exfalso; simp only [beq_iff_eq] at hcbz_x1; exact herr_nz hcbz_x1
        · rw [uninit48_split_8_40 (rb.sp - 224#64) hsp0_224]
          refine reaches_forget_any (rb.sp - 224#64 + 104#64) (leBytes64 (rb.sp - 224#64)) 8
            (by simp [leBytes64]) (by unfold ptsToU64; sep_frame; exact Entails.rfl) ?_
          sym_steps to 0x288
          apply reaches_perm_from_2nd
          · exact spk_push_err_at_288 m rDv.x1
              (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_5Atom.id)
              (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_6Atom.id) 2#64 slicePtr
              rec opt dqSlice bs (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72) physOut slotsOut
              rb hsp hsp224 hsret_bd hopt_step hpa_p1 hsa_p1 hpa_p2 hsa_p2
              hpl hcode hext (spkSavedRegs_step hs_dv) hoff48 rfl rfl rfl rfl
          · unfold SpkSavedArea SpkFieldsStackOwn ptsToU64; sep_frame

set_option maxHeartbeats 400000 in
theorem spk_branch_tag5_at_b0 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (wt : WireType) (slicePtr : BitVec 64)
    (rec : SignedPreKeyRecordStructure) (opt : Option SignedPreKeyRecordStructure)
    (dqSlice : Dfrac) (bs rest : List (BitVec 8))
    (curLen curSteps paCur saCur physOut slotsOut : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat)
    (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64) (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs_cap : bs.length ≤ FILE_CAP)
    (hrest_lt : rest.length < curLen) (hrest_le : rest.length ≤ bs.length)
    (hrest_drop : rest = bs.drop (bs.length - rest.length))
    (hopt_step : match SignedPreKeyRecordStructure.mergeField rec 5 wt rest with
      | none => opt = none
      | some (rec', nextBs) =>
        opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField nextBs.length rec' nextBs ∧
          spkDecodeSteps nextBs.length rec' nextBs + 1 ≤ curSteps)
    (hpa_cur : spkLoopPhys curSteps ≤ paCur) (hsa_cur : spkLoopSlots curSteps ≤ saCur)
    (hpa_rem : physOut ≤ paCur - spkLoopPhys curSteps)
    (hsa_rem : slotsOut ≤ saCur - spkLoopSlots curSteps)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m)
    (ih : SpkLoopIH ctx m slicePtr dqSlice bs opt curLen physOut slotsOut rb)
    (hs : SpkSavedRegs rb r) (hx0_wt : r.x0 = BitVec.ofNat 64 wt.toNat) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0xb0#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
        CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
        ptsToUninit (rb.sp - 224#64 + 112#64) 48 ∗
        ptsToUninit rb.x0 88 ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hsp0_224 := spk_sub224_bound hsp224
  rcases spk_off_eq (rb.sp - 224#64) with
    ⟨hoff56, hoff48, hoff40, hoff39, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only [SpkSavedArea, SpkFieldsStackOwn]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1; have hx24_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x0 := BitVec.ofNat 64 wt.toNat, x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx24_r hx0_wt
    subst hsp_r hx29_r hx19_r hx24_r hx0_wt; rfl]
  sym_steps; sym_branch hbne_wt
  · have hwt_ne : wt ≠ .sixtyFourBit := by
      intro heq; subst heq; simp [WireType.toNat] at hbne_wt
    have hopt_none : opt = none := by
      dsimp only [SignedPreKeyRecordStructure.mergeField, mergeFixed64] at hopt_step
      simp [hwt_ne] at hopt_step; exact hopt_step
    sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
    refine forget_cursor_and_slice (rb.sp - 224#64) _ _ (by sep_frame; exact Entails.rfl) ?_
    rw [uninit48_split_8_1_1_38 (rb.sp - 224#64)]
    sym_steps to 0x260
    refine spk_reaches_materialize_any (rb.sp - 224#64 + 122#64) 38 (by sep_frame; exact Entails.rfl)
      fun pad38 hpad38 => ?_
    have h112_bd : (rb.sp - 224#64 + 112#64).toNat + 48 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 112 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 112 < 2 ^ 64)]; omega
    let bActual := (BitVec.ofNat 64 wt.toNat).truncate 8
    let kindBs := leBytes64 0x8000000000000006#64 ++ ([bActual] ++ ([1#8] ++ pad38))
    have hcomb1 : (ptsTo (rb.sp - 224#64 + 121#64) .full [1#8] ∗
        ptsTo (rb.sp - 224#64 + 122#64) .full pad38) =
        ptsTo (rb.sp - 224#64 + 121#64) .full ([1#8] ++ pad38) := by
      have h := ptsTo_append (addr := rb.sp - 224#64 + 121#64) (dq := .full)
        (bs1 := [1#8]) (bs2 := pad38) (by simp [hpad38])
      rw [show ([1#8] : List (BitVec 8)).length = 1 from rfl,
        show (rb.sp - 224#64 + 121#64) + 1#64 = rb.sp - 224#64 + 122#64 by bv_omega] at h
      exact h.symm
    have hcomb2 : (ptsTo (rb.sp - 224#64 + 120#64) .full [bActual] ∗
        ptsTo (rb.sp - 224#64 + 121#64) .full ([1#8] ++ pad38)) =
        ptsTo (rb.sp - 224#64 + 120#64) .full ([bActual] ++ ([1#8] ++ pad38)) := by
      have h := ptsTo_append (addr := rb.sp - 224#64 + 120#64) (dq := .full)
        (bs1 := [bActual]) (bs2 := [1#8] ++ pad38) (by simp [hpad38])
      rw [show ([bActual] : List (BitVec 8)).length = 1 from rfl,
        show (rb.sp - 224#64 + 120#64) + 1#64 = rb.sp - 224#64 + 121#64 by bv_omega] at h
      exact h.symm
    have hcomb3 : (ptsTo (rb.sp - 224#64 + 112#64) .full (leBytes64 0x8000000000000006#64) ∗
        ptsTo (rb.sp - 224#64 + 120#64) .full ([bActual] ++ ([1#8] ++ pad38))) =
        ptsTo (rb.sp - 224#64 + 112#64) .full kindBs := by
      have h := ptsTo_append (addr := rb.sp - 224#64 + 112#64) (dq := .full)
        (bs1 := leBytes64 0x8000000000000006#64) (bs2 := [bActual] ++ ([1#8] ++ pad38))
        (by simp [leBytes64, hpad38])
      rw [show (leBytes64 0x8000000000000006#64).length = 8 by simp,
        show (rb.sp - 224#64 + 112#64) + 8#64 = rb.sp - 224#64 + 120#64 by bv_omega] at h
      exact h.symm
    sep_rw [Entails.of_eq hcomb1]; sep_rw [Entails.of_eq hcomb2]; sep_rw [Entails.of_eq hcomb3]
    rcases spk_step1_budget hpa_cur hsa_cur hpa_rem hsa_rem with
      ⟨hpa_2, hsa_2, hpa_r2, hsa_r2, _, _, _, _, _, _, _, _, _⟩
    apply reaches_push_front; apply reaches_perm_from_2nd
    · exact spk_from_and_push_at_260 m slicePtr kindBs rec opt dqSlice bs paCur saCur physOut slotsOut
        rb hsp hsp224 hsret_bd hopt_none
        (prostKindNonOwning_of_word ([bActual] ++ ([1#8] ++ pad38)) (by simp [hpad38]) (k := 6) (by decide) rfl)
        hpa_2 hsa_2 hpa_r2 hsa_r2
        hpl hcode hext (spkSavedRegs_step hs)
    · unfold SpkSavedArea SpkFieldsStackOwn; sep_frame
  · have hwt_eq : wt = .sixtyFourBit := by
      cases wt <;> first | rfl | (simp [WireType.toNat] at hbne_wt)
    subst hwt_eq
    rcases spk_step1_budget hpa_cur hsa_cur hpa_rem hsa_rem with
      ⟨hpa_2, hsa_2, hpa_r2, hsa_r2, _, _, _, _, _, _, _, _, hnext_bud⟩
    sym_open_inv [CliProstBufCursorOwn] as ⟨hbpp_bd, hsl_bd, hrest_bd⟩
    sym_steps; sym_branch hblo8
    · have hlt8 : rest.length < 8 := by
        have hlt_bv : BitVec.ofNat 64 rest.length < 8#64 := by simpa using hblo8
        rw [BitVec.lt_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold FILE_CAP at hbs_cap; omega : rest.length < 2 ^ 64)] at hlt_bv
        exact hlt_bv
      have hopt_none : opt = none := by
        dsimp only [SignedPreKeyRecordStructure.mergeField, mergeFixed64] at hopt_step
        rcases rest with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩
        any_goals simpa using hopt_step
        simp at hlt8; omega
      refine forget_cursor_and_slice (rb.sp - 224#64) _ _ (by sep_frame; exact Entails.rfl) ?_
      rw [uninit48_split_8_40 (rb.sp - 224#64) hsp0_224]
      sym_steps to 0x260
      refine spk_reaches_materialize_any (rb.sp - 224#64 + 120#64) 40 (by sep_frame; exact Entails.rfl)
        fun pad40 hpad40 => ?_
      have h112_bd : (rb.sp - 224#64 + 112#64).toNat + 48 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 112 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 112 < 2 ^ 64)]; omega
      have hcomb : (ptsTo (rb.sp - 224#64 + 112#64) .full (leBytes64 0x8000000000000007#64) ∗
          ptsTo (rb.sp - 224#64 + 120#64) .full pad40) =
          ptsTo (rb.sp - 224#64 + 112#64) .full (leBytes64 0x8000000000000007#64 ++ pad40) := by
        have h := ptsTo_append (addr := rb.sp - 224#64 + 112#64) (dq := .full)
          (bs1 := leBytes64 0x8000000000000007#64) (bs2 := pad40) (by simp [leBytes64, hpad40])
        rw [show (leBytes64 0x8000000000000007#64).length = 8 by simp,
          show (rb.sp - 224#64 + 112#64) + 8#64 = rb.sp - 224#64 + 120#64 by bv_omega] at h
        exact h.symm
      sep_rw [Entails.of_eq hcomb]
      apply reaches_push_front; apply reaches_perm_from_2nd
      · exact spk_from_and_push_at_260 m slicePtr (leBytes64 0x8000000000000007#64 ++ pad40)
          rec opt dqSlice bs paCur saCur physOut slotsOut rb hsp hsp224 hsret_bd hopt_none
          (prostKindNonOwning_of_word pad40 hpad40 (k := 7) (by decide) rfl)
          hpa_2 hsa_2 hpa_r2 hsa_r2
          hpl hcode hext (spkSavedRegs_step hs)
      · unfold SpkSavedArea SpkFieldsStackOwn; sep_frame
    · have hge8 : 8 ≤ rest.length := by
        have hnot : ¬ (BitVec.ofNat 64 rest.length < 8#64) := by simpa using hblo8
        rw [BitVec.lt_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold FILE_CAP at hbs_cap; omega : rest.length < 2 ^ 64)] at hnot
        change ¬ rest.length < 8 at hnot; omega
      rcases rest with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, nextBs⟩⟩⟩⟩⟩⟩⟩⟩
      any_goals (simp at hge8)
      dsimp only [SignedPreKeyRecordStructure.mergeField, mergeFixed64] at hopt_step
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, Option.map_some] at hopt_step
      have hrl : (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs).length = nextBs.length + 8 := by simp
      have hsplit_bs : ptsTo slicePtr dqSlice bs =
          (ptsTo slicePtr dqSlice (bs.take (bs.length - (nextBs.length + 8))) ∗
           ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - (nextBs.length + 8))) dqSlice
             (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs)) := by
        have h := LibsignalBinary.Proofs.Cli.ParseProstSkip1.ptsTo_split_at_drop (dq := dqSlice) hslice_bd hrest_le hrest_drop
        rwa [hrl] at h
      have hadd8_eq : (slicePtr + BitVec.ofNat 64 (bs.length - (nextBs.length + 8))) + 8#64 =
          slicePtr + BitVec.ofNat 64 (bs.length - (nextBs.length + 8) + 8) := by
        simp [BitVec.ofNat_add, BitVec.add_assoc]
      have hsplit_8 : ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - (nextBs.length + 8))) dqSlice
            (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs) =
          (ptsToU64 (slicePtr + BitVec.ofNat 64 (bs.length - (nextBs.length + 8))) dqSlice
             (le64 b0 b1 b2 b3 b4 b5 b6 b7) ∗
           ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - (nextBs.length + 8) + 8)) dqSlice nextBs) := by
        have heq : b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs =
            leBytes64 (le64 b0 b1 b2 b3 b4 b5 b6 b7) ++ nextBs := by
          rw [leBytes64_le64]; rfl
        conv_lhs => rw [heq]
        have h := ptsTo_append (addr := slicePtr + BitVec.ofNat 64 (bs.length - (nextBs.length + 8)))
          (dq := dqSlice) (bs1 := leBytes64 (le64 b0 b1 b2 b3 b4 b5 b6 b7)) (bs2 := nextBs)
          (by simp [leBytes64]; unfold FILE_CAP at hbs_cap; rw [hrl] at hrest_le; omega)
        rwa [show (leBytes64 (le64 b0 b1 b2 b3 b4 b5 b6 b7)).length = 8 by simp, hadd8_eq] at h
      rw [hrl, hsplit_bs, hsplit_8]
      sym_steps to 0x5c
      sep_rw [Entails.of_eq hsplit_8.symm]
      sep_rw [Entails.of_eq hsplit_bs.symm]
      have hsuf8 : nextBs.length ≤ (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs).length ∧
          nextBs = (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs).drop
            ((b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs).length - nextBs.length) := by
        refine ⟨by simp; omega, ?_⟩
        rw [hrl, show nextBs.length + 8 - nextBs.length = 8 by omega]; rfl
      obtain ⟨hn_le_bs, hn_drop_bs⟩ := drop_chain hrest_le hrest_drop hsuf8.1 hsuf8.2
      have hptr8 : slicePtr + BitVec.ofNat 64 (bs.length - (nextBs.length + 8) + 8) =
          slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length) := by
        rw [hrl] at hrest_le
        rw [show bs.length - (nextBs.length + 8) + 8 = bs.length - nextBs.length by omega]
      have hlen8 : BitVec.ofNat 64 (nextBs.length + 8) - 8#64 = BitVec.ofNat 64 nextBs.length :=
        bv64_ofNat_sub (by omega) (by unfold FILE_CAP at hbs_cap; rw [hrl] at hrest_le; omega)
      have hnew_bd : (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length)).toNat + nextBs.length ≤ 2 ^ 64 := by
        have h := cursor_advance_bound hslice_bd (Nat.sub_le bs.length nextBs.length)
        rwa [Nat.sub_sub_self hn_le_bs] at h
      have hpack_cur :
          (ptsToU64 (rb.sp - 224#64 + 104#64) .full (rb.sp - 224#64) ∗
           ptsToU64 (rb.sp - 224#64) .full (slicePtr + BitVec.ofNat 64 (bs.length - (nextBs.length + 8) + 8)) ∗
           ptsToU64 (rb.sp - 224#64 + 8#64) .full (BitVec.ofNat 64 (nextBs.length + 8) - 8#64)) ⊢
          CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
            (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length)) nextBs := by
        rw [hptr8, hlen8]
        exact pure_sepConj_intro_left ⟨hbpp_bd, hsl_bd, hnew_bd⟩ (by sep_perm)
      have hlt_cur : nextBs.length < curLen := by rw [hrl] at hrest_lt; omega
      rcases hnext_bud _ (Nat.le_of_succ_le hopt_step.2) with ⟨hpa_n, hsa_n, hpa_rn, hsa_rn⟩
      apply reaches_push_front; apply reaches_perm_from_2nd
      · exact spk_after_field_at_5c m slicePtr
          { rec with timestamp := le64 b0 b1 b2 b3 b4 b5 b6 b7 } opt
          dqSlice bs nextBs curLen paCur saCur physOut slotsOut
          rb hsp hsp224 hsret_bd hbs_cap hlt_cur hn_le_bs hn_drop_bs hopt_step.1
          hpa_n hsa_n hpa_rn hsa_rn hcode ih (spkSavedRegs_step hs)
      · sep_rw [hpack_cur]
        unfold SpkSavedArea SpkFieldsStackOwn ptsToU64
        sep_frame

theorem spk_branch_skip_at_12c {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (wt : WireType) (tag : Nat) (slicePtr : BitVec 64)
    (rec : SignedPreKeyRecordStructure) (opt : Option SignedPreKeyRecordStructure)
    (dqSlice : Dfrac) (bs rest : List (BitVec 8))
    (curLen curSteps paCur saCur physOut slotsOut : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat)
    (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64) (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs_cap : bs.length ≤ FILE_CAP) (htag_lt : tag < 2 ^ 32)
    (hrest_lt : rest.length < curLen) (hrest_le : rest.length ≤ bs.length)
    (hrest_drop : rest = bs.drop (bs.length - rest.length))
    (hopt_step : match skipUnknown rec tag wt rest with
      | none => opt = none
      | some (rec', nextBs) =>
        opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField nextBs.length rec' nextBs ∧
          spkDecodeSteps nextBs.length rec' nextBs + 1 ≤ curSteps)
    (hpa_cur : spkLoopPhys curSteps ≤ paCur) (hsa_cur : spkLoopSlots curSteps ≤ saCur)
    (hpa_rem : physOut ≤ paCur - spkLoopPhys curSteps)
    (hsa_rem : slotsOut ≤ saCur - spkLoopSlots curSteps)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m)
    (ih : SpkLoopIH ctx m slicePtr dqSlice bs opt curLen physOut slotsOut rb)
    (hs : SpkSavedRegs rb r)
    (hx0_wt : r.x0.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hx1_tag : r.x1.truncate 32 = BitVec.ofNat 32 tag) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x12c#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
        CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
        ptsToUninit (rb.sp - 224#64 + 112#64) 48 ∗
        ptsToUninit rb.x0 88 ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hv134 := hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x134
  have hsk_stack : 96 * (100 + 1) + 160 + m.mallocStackNeed ≤ spkDecodeSubStack m :=
    (spkDecodeSubStack_bounds m).2.2.1
  have hoff56 := (spk_off_eq (rb.sp - 224#64)).1
  have hsplit_bs : ptsTo slicePtr dqSlice bs =
      (ptsTo slicePtr dqSlice (bs.take (bs.length - rest.length)) ∗
       ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rest) :=
    LibsignalBinary.Proofs.Cli.ParseProstSkip1.ptsTo_split_at_drop (dq := dqSlice) hslice_bd hrest_le hrest_drop
  dsimp only [SpkSavedArea, SpkFieldsStackOwn]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1; have hx24_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx24_r
    subst hsp_r hx29_r hx19_r hx24_r; rfl]
  rw [hsplit_bs]
  rcases spk_step1_budget hpa_cur hsa_cur hpa_rem hsa_rem with
    ⟨_, _, _, _, hpa72, hsa72, _, _, _, _, hpa_e, hsa_e, hnext_bud⟩
  sym_steps to 0x134
  have hr64 : rest.length < 2 ^ 64 := by unfold FILE_CAP at hbs_cap; omega
  have htag_toNat : (BitVec.ofNat 32 tag).toNat = tag := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htag_lt]
  have h100_lt : 100 < 2 ^ 32 := by decide
  sym_call (cli_prost_skip_field_atom_ok m wt (BitVec.ofNat 32 tag) 100
    (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
    (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rest paCur saCur hr64
    hpl hctx hext)
  have hcs_sk : CalleeSavedPreserved _ _ := ‹_›
  have hs_sk := spkSavedRegs_after_call hs hcs_sk
  sym_bind_regs rSk
  rw [htag_toNat]
  cases hsk : skipField (2 * rest.length + 2) 100 tag wt rest with
  | some nextBs =>
    dsimp only []
    sep_rw [Entails.of_eq hsplit_bs.symm]
    dsimp only [skipUnknown, recursionLimit] at hopt_step
    rw [hsk] at hopt_step; dsimp only [Option.map] at hopt_step
    obtain ⟨hn_le_r, hn_drop_r⟩ := skipField_some_suffix _ _ _ _ _ _ hsk
    obtain ⟨hn_le_bs, hn_drop_bs⟩ := drop_chain hrest_le hrest_drop hn_le_r hn_drop_r
    sym_open_inv as ⟨hx0_0⟩
    rw [show bs.length - rest.length + (rest.length - nextBs.length) = bs.length - nextBs.length by omega]
    sym_branch hcbz
    · rcases hnext_bud _ (Nat.le_of_succ_le hopt_step.2) with ⟨hpa_n, hsa_n, hpa_rn, hsa_rn⟩
      apply reaches_perm_from_2nd
      · exact spk_after_field_at_5c m slicePtr rec opt dqSlice bs nextBs curLen paCur saCur
          physOut slotsOut rb hsp hsp224 hsret_bd hbs_cap (by omega) hn_le_bs hn_drop_bs hopt_step.1
          hpa_n hsa_n hpa_rn hsa_rn hcode ih (spkSavedRegs_step hs_sk)
      · unfold SpkSavedArea SpkFieldsStackOwn; sep_frame
    · exfalso; rw [hx0_0] at hcbz; simp at hcbz
  | none =>
    dsimp only []
    sep_rw [Entails.of_eq hsplit_bs.symm]
    dsimp only [skipUnknown, recursionLimit] at hopt_step
    rw [hsk] at hopt_step; dsimp only [Option.map] at hopt_step
    have hpeek := cliProstDecodeErr0Own_peek_nz m.Block rSk.x0
    refine Reaches.mono_pre (by sep_rw [hpeek]; exact Entails.rfl) ?_
    sym_open_inv as ⟨herr_nz⟩
    sym_branch hcbz
    · exfalso; simp only [beq_iff_eq] at hcbz; exact herr_nz hcbz
    · sym_steps to 0x290
      sym_bind_regs rErr
      have hbox := prostDecodeErrorBox4_of_err0 m.Block rSk.x0
      sep_rw [hbox]
      refine reaches_forget_any (rb.sp - 224#64 + 104#64) (leBytes64 (rb.sp - 224#64)) 8
        (by simp [leBytes64]) (by unfold ptsToU64; sep_frame; exact Entails.rfl) ?_
      rw [hopt_step]
      refine Reaches.mono_pre ?_
        (spk_epilogue_err_at_290 (r := rErr) m rSk.x0 slicePtr rec dqSlice bs
          (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72) physOut slotsOut
          rb hsp hsp224 hsret_bd herr_nz hpa_e hsa_e
          hpl hcode hext (spkSavedRegs_step hs_sk) rfl)
      unfold SpkSavedArea SpkFieldsStackOwn
      rw [← uninit56_of_8_48 (rb.sp - 224#64)]
      sep_frame

end LibsignalBinary.Proofs.Cli.ParseProstDecode2
