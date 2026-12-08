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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Cli.AutoCliTransfer

/-!
# `libsignal_cli` & `libsignal_cli_handshake` `drop_glue<SignalProtocolError>` (`Cli.StoresDropSpe`)

Proves `0-sorry` `AbiCallOk` contracts (`_val_atom_ok`, `_any_atom_ok`, `_atom_ok`) for
`cliDropGlueSpeAtom` and transfers them to `handshakeDropGlueSpeAtom` (`46i` + `.rodata` jump
tables) via `AutoCliTransfer` (`rfl_kernel`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresDropSpe

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Entails
  Reaches ReachesAt regsOwn StackBelow ptsTo ptsToU64 ptsToUninit sepConj_assoc
  sepConj_mono_left sepConj_mono_right sepConj_elim_right sepExists_mono
  pure_sepConj_elim_left pure_sepConj_intro_left pers_dup
  roDataAtomLoaded_extract_slice conditionHolds_CS_addPState
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.LibsignalSession (SignalProtocolError)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.RustStd (rustDeallocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord RustVecU8Own
  isSpeStringTag isSpeCopyTag SpeRuntimeVal SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn
  SignalProtocolErrorOwn
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  CliStoresDropPlacement CliStoresDropLoadedCtx freeBlockNoRefundSpec dealloc_no_refund_in_runtime_ctx
  cliDropGlueSpeAtom cliDropGlueSpeJtAtom handshakeDropGlueSpeAtom handshakeDropGlueSpeJtAtom
  pure_eq_true reaches_bind_framed reaches_forget_ptsTo
  reaches_merge_uninit reaches_forget_vecHdr24 reaches_forget_vec_data reaches_forget_niche_tail
  ofNat64_eq_zero_iff ofNat64_sub_one CsAboveX19
)
open LibsignalBinary.Generated.Cli (
  libsignal_cli_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtomId
)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (
  PlRemap ctx_codeAtomLoaded_of_checkTwin ctx_roDataAtomLoaded_of_checkTwin abiCallOk_of_twin_entry
)

local macro "prove_cs" : tactic => `(tactic|
  (try dsimp only [CsAboveX19] at *
   repeat cases ‹CalleeSavedPreserved _ _›
   try dsimp only at *
   refine { x19_eq := ?_, x20_eq := ?_, x21_eq := ?_, x22_eq := ?_, x23_eq := ?_,
            x24_eq := ?_, x25_eq := ?_, x26_eq := ?_, x27_eq := ?_, x28_eq := ?_,
            x29_eq := ?_, sp_eq := ?_, d8_eq := ?_, d9_eq := ?_, d10_eq := ?_,
            d11_eq := ?_, d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;>
   first
   | rfl
   | assumption
   | exact Eq.trans ‹_› ‹_›
   | exact Eq.trans ‹_› (Eq.trans ‹_› ‹_›)
   | exact Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› ‹_›))
   | exact Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› ‹_›)))
   | simp))

local macro "unpack_cs" h:ident : tactic => `(tactic|
  (dsimp only [CsAboveX19] at $h:ident;
   rcases $h:ident with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩))

private theorem spe_tag_facts {tag : Nat} (hle : tag ≤ 34) :
    (speTagBaseWord + BitVec.ofNat 64 tag) ^^^ 0x8000000000000000#64 = BitVec.ofNat 64 tag ∧
    decide (BitVec.ofNat 64 tag < 35#64) = true ∧
    decide (27#64 < BitVec.ofNat 64 tag) = decide (27 < tag) := by
  match tag with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 => decide
  | n + 35 => omega

private theorem cli_spe_jt_copy_byte {tag : Nat} (hle : tag ≤ 27) (hcopy : isSpeCopyTag tag = true) :
    cliDropGlueSpeJtAtom.bytes.getD tag 0#8 = 27#8 := by
  match tag with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => revert hcopy; decide
  | n + 28 => omega

private theorem cli_spe_jt_string_byte {tag : Nat} (hstr : isSpeStringTag tag = true) :
    tag ≤ 27 ∧ cliDropGlueSpeJtAtom.bytes.getD tag 0#8 = 0#8 := by
  have hle : tag ≤ 27 := by simp only [isSpeStringTag, Bool.or_eq_true, beq_iff_eq] at hstr; omega
  match tag with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => revert hstr; decide

private theorem cli_spe_jt_19_byte : cliDropGlueSpeJtAtom.bytes.getD 19 0#8 = 19#8 := by decide

private theorem cli_spe_jt_slice_eq {idx : Nat} (hle : idx ≤ 27) :
    idx + 1 ≤ cliDropGlueSpeJtAtom.size ∧
    (cliDropGlueSpeJtAtom.bytes.drop idx).take 1 = [cliDropGlueSpeJtAtom.bytes.getD idx 0#8] := by
  match idx with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => decide
  | n + 28 => omega

private theorem spe_snf_some_flags {cap : Nat} (h1 : 1 ≤ cap) (h63 : cap < 2 ^ 63) :
    ¬ ((BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64) < 35#64) ∧
    ConditionHolds .HI (AtomSep.addPState (BitVec.ofNat 64 cap - 1#64) 3#64) = false := by
  have htn : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmsb : (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).msb = true := by
    rw [BitVec.msb_xor, BitVec.msb_eq_toNat, htn, decide_eq_false (by omega)]; rfl
  have hx9_ge : 2 ^ 63 ≤ (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).toNat := by
    rw [BitVec.msb_eq_toNat, decide_eq_true_eq] at hmsb; exact hmsb
  have hlt35 : ¬ ((BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64) < 35#64) := by
    rw [BitVec.lt_def, show (35#64 : BitVec 64).toNat = 35 from rfl]; omega
  have hsub_tn : (BitVec.ofNat 64 cap - 1#64).toNat = cap - 1 := by
    rw [ofNat64_sub_one h1 h63, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcs : (AtomSep.addPState (BitVec.ofNat 64 cap - 1#64) 3#64).c = false := by
    change ConditionHolds .CS (AtomSep.addPState (BitVec.ofNat 64 cap - 1#64) 3#64) = false
    rw [conditionHolds_CS_addPState, hsub_tn, show (3#64 : BitVec 64).toNat = 3 from rfl]
    exact decide_eq_false (by omega)
  exact ⟨hlt35, by simp [ConditionHolds, hcs]⟩

private theorem reaches_drop_3rd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D : SepProp} {post : BitVec 64 → SepProp} (hk : Reaches onExit pc (A ∗ B ∗ D) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D) post :=
  Reaches.mono_pre (sepConj_mono_right A (sepConj_mono_right B (sepConj_elim_right C D))) hk

private theorem reaches_with_cli_jt_byte {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc1 pc2 : BitVec 64} {ctx P Q : SepProp} [SepPersistent ctx]
    (hro : ctx ⊢ RODataAtomLoaded cliDropGlueSpeJtAtom pl) (idx : Nat) (hle : idx ≤ 27)
    (hk : ReachesAt onExit pc1 pc2
      (ctx ∗ ptsTo (pl.atomAddr libsignal_cli_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtomId +
        BitVec.ofNat 64 idx) .discarded [cliDropGlueSpeJtAtom.bytes.getD idx 0#8] ∗ P) Q) :
    ReachesAt onExit pc1 pc2 (ctx ∗ P) Q := by
  unfold ReachesAt at hk ⊢; obtain ⟨hsub, htake⟩ := cli_spe_jt_slice_eq hle
  have hslice : RODataAtomLoaded cliDropGlueSpeJtAtom pl ⊢
      ptsTo (pl.atomAddr libsignal_cli_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtomId +
        BitVec.ofNat 64 idx) .discarded [cliDropGlueSpeJtAtom.bytes.getD idx 0#8] := by
    change RODataAtomLoaded cliDropGlueSpeJtAtom pl ⊢
      ptsTo (pl.atomAddr cliDropGlueSpeJtAtom.id + BitVec.ofNat 64 idx) .discarded
        [cliDropGlueSpeJtAtom.bytes.getD idx 0#8]
    rw [← htake]; exact roDataAtomLoaded_extract_slice hsub
  have hdup := Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx (Entails.trans hro hslice))
  exact Reaches.mono_pre (Entails.trans (sepConj_mono_left P hdup) (by rw [sepConj_assoc]; exact Entails.rfl)) hk

private theorem reaches_finish_tail_dealloc_raw {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} (m : MallocngIface onExit pl)
    (rb0 rb1 : MachineRegs) (ptr : BitVec 64) (req pa sa stackCap : Nat)
    (hdealloc : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed))
    (hsp0 : rb0.sp.toNat % 16 = 0) (hcap : m.freeStackNeed ≤ stackCap)
    (hx30 : rb1.x30 = rb0.x30) (hcs01 : CalleeSavedPreserved rb0 rb1) (hpre : ptr ≠ 0#64 ∧ rb1.x0 = ptr)
    (hframe : P ⊢ ctx ∗ regsOwn rb1 ∗ StackBelow rb0.sp stackCap ∗
      ((ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa) ∗ R)) :
    Reaches onExit (pl.symAddr rustDeallocSym) P
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp stackCap ∗ (R ∗ m.Heap pa sa)) := by
  have hsp1 : rb1.sp = rb0.sp := hcs01.sp_eq
  have hcall := (hdealloc.frame R) rb1 stackCap (hsp1 ▸ hsp0) hcap
  dsimp only [AbiSpec.frame, freeBlockNoRefundSpec] at hcall
  rw [hsp1, hx30, pure_eq_true ⟨hpre.2, hpre.1⟩] at hcall
  refine Reaches.mono_pre (Entails.trans hframe (by sep_frame)) (Reaches.mono_post ?_ hcall)
  intro pc'; refine sepConj_mono_right _ (sepExists_mono fun rb2 => ?_)
  exact pure_sepConj_elim_left fun hcs12 =>
    pure_sepConj_intro_left (CalleeSavedPreserved.trans hcs01 hcs12) (by sep_perm)

private theorem jt_pc_0 (jtStart : BitVec 64) :
    jtStart + 64#64 + BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) <<< 2 = jtStart + 0x40#64 := by bv_omega
private theorem jt_pc_19 (jtStart : BitVec 64) :
    jtStart + 64#64 + BitVec.zeroExtend 64 (BitVec.truncate 32 19#64) <<< 2 = jtStart + 0x8c#64 := by bv_omega
private theorem jt_pc_27 (jtStart : BitVec 64) :
    jtStart + 64#64 + BitVec.zeroExtend 64 (BitVec.truncate 32 27#64) <<< 2 = jtStart + 0xac#64 := by bv_omega

@[expose] def dropGlueSpeValSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (rv : SpeRuntimeVal) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ SignalProtocolErrorValOwn block selfPtr .full rv ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 48 ∗ heap physAvail slotsAvail

#derive_abi_frames dropGlueSpeValSpec

private theorem cli_spe_jt_19_const {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hcode : ctx ⊢ CodeAtomLoaded cliDropGlueSpeAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded cliDropGlueSpeJtAtom pl) (rb0 rbInit : MachineRegs) (w : BitVec 64)
    (hsp : rbInit.sp = rb0.sp - 32#64) (hcs0 : CsAboveX19 rb0 rbInit)
    (hlt_f : ¬ ((w ^^^ 0x8000000000000000#64) < 35#64))
    (hhi_t : ConditionHolds .HI (AtomSep.addPState (w - 1#64) 3#64) = true) :
    ReachesAt onExit (pl.atomAddr cliDropGlueSpeAtom.id + 0x0c#64) (pl.atomAddr cliDropGlueSpeAtom.id + 0xac#64)
      (ctx ∗ (regsOwn rbInit ∗ ptsToU64 rbInit.x0 .full w))
      (∃ₛ rb1, ⌜rb1.sp = rb0.sp - 32#64 ∧ CsAboveX19 rb0 rb1⌝ ∗ regsOwn rb1 ∗ ptsToU64 rbInit.x0 .full w) := by
  refine reaches_with_cli_jt_byte hro 19 (by decide) ?_; unfold ReachesAt; rw [cli_spe_jt_19_byte]
  sym_steps to 0x20; simp only [hlt_f, decide_false, Bool.false_eq_true, ↓reduceIte]
  sym_steps to 0x3c; sym_step; rw [jt_pc_19]; sym_steps to 0x94; sym_branch _hbhi
  sym_bind_regs rb1; refine reaches_drop_3rd ?_; sym_pack_post [rb1]; prove_cs

/-- Context-generic `drop_glue<SignalProtocolError>` contract for `cliDropGlueSpeAtom`. -/
theorem cli_drop_glue_spe_val_raw_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64)
    (rv : SpeRuntimeVal) (physAvail slotsAvail : Nat)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded cliDropGlueSpeAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded cliDropGlueSpeJtAtom pl)
    (hdealloc : ∀ ptr req, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req physAvail slotsAvail m.freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueSpeAtom.id) ctx
      (dropGlueSpeValSpec m.Heap m.Block selfPtr rv physAvail slotsAvail m.freeStackNeed) := by
  have hven58 := hno_ven cliDropGlueSpeAtom.id 0x58
  have hvenA8 := hno_ven cliDropGlueSpeAtom.id 0xa8
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueSpeValSpec]
  cases rv with
  | copy tag payload40 =>
    dsimp only [SignalProtocolErrorValOwn]; sym_open_inv as ⟨hx0, _, hcopy, hpl40⟩; subst hx0
    have htag34 : tag ≤ 34 := by
      simp only [isSpeCopyTag, Bool.and_eq_true, decide_eq_true_eq] at hcopy; exact hcopy.1.1.1
    obtain ⟨hxor, hlt35, hgt27⟩ := spe_tag_facts htag34
    sym_stack_alloc 32; by_cases hle27 : tag ≤ 27
    · have hbyte := cli_spe_jt_copy_byte hle27 hcopy; have hgt_f : decide (27 < tag) = false := decide_eq_false (by omega)
      sym_steps to 0x0c; sym_bind_regs rbInit
      have hs_jt : ReachesAt onExit (pl.atomAddr cliDropGlueSpeAtom.id + 0x0c#64)
          (pl.atomAddr cliDropGlueSpeAtom.id + 0xac#64)
          (ctx ∗ (regsOwn rbInit ∗ ptsToU64 rb0.x0 .full (speTagBaseWord + BitVec.ofNat 64 tag)))
          (∃ₛ rb1, ⌜rb1.sp = rb0.sp - 32#64 ∧ CsAboveX19 rb0 rb1⌝ ∗
            regsOwn rb1 ∗ ptsToU64 rb0.x0 .full (speTagBaseWord + BitVec.ofNat 64 tag)) := by
        refine reaches_with_cli_jt_byte hro tag hle27 ?_; unfold ReachesAt; rw [hbyte]; sym_steps to 0x24; sym_branch hbhi
        · simp only [hxor, hlt35, ↓reduceIte, hgt27, hgt_f] at hbhi; cases hbhi
        · simp only [hxor, hlt35, ↓reduceIte]; sym_steps to 0x3c; sym_step; rw [jt_pc_27]
          sym_bind_regs rb1; refine reaches_drop_3rd ?_; sym_pack_post [rb1]; prove_cs
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_jt ?_
      sym_open_inv as ⟨rb1, hsp1, hcs1⟩; have hr1 : rb1 = { rb1 with sp := rb0.sp - 32#64 } := by cases rb1; subst hsp1; rfl
      rw [hr1]; sym_steps; sym_stack_free
      refine reaches_forget_niche_tail rb0.x0 _ 48 (by sep_frame; exact Entails.rfl) (by omega) ?_
      unpack_cs hcs1; sym_ret
    · have hgt_t : decide (27 < tag) = true := decide_eq_true (by omega)
      sym_steps to 0x24; sym_branch hbhi
      · sym_steps; sym_stack_free
        refine reaches_forget_niche_tail rb0.x0 _ 48 (by sep_frame; exact Entails.rfl) (by omega) ?_; sym_ret
      · simp only [hxor, hlt35, ↓reduceIte, hgt27, hgt_t] at hbhi; cases hbhi
  | withString tag strBytes tail16 =>
    dsimp only [SignalProtocolErrorValOwn]; sym_open_inv as ⟨hx0, _, hstr, htail16⟩; subst hx0
    obtain ⟨hle27, hbyte⟩ := cli_spe_jt_string_byte hstr
    obtain ⟨hxor, hlt35, hgt27⟩ := spe_tag_facts (tag := tag) (by omega)
    have hgt_f : decide (27 < tag) = false := decide_eq_false (by omega)
    sym_stack_alloc 32; sym_steps to 0x0c; sym_bind_regs rbInit
    have hs_jt : ReachesAt onExit (pl.atomAddr cliDropGlueSpeAtom.id + 0x0c#64)
        (pl.atomAddr cliDropGlueSpeAtom.id + 0x40#64)
        (ctx ∗ (regsOwn rbInit ∗ ptsToU64 rb0.x0 .full (speTagBaseWord + BitVec.ofNat 64 tag)))
        (∃ₛ rb1, ⌜rb1.sp = rb0.sp - 32#64 ∧ rb1.x0 = rb0.x0 ∧ CsAboveX19 rb0 rb1⌝ ∗
          regsOwn rb1 ∗ ptsToU64 rb0.x0 .full (speTagBaseWord + BitVec.ofNat 64 tag)) := by
      refine reaches_with_cli_jt_byte hro tag hle27 ?_; unfold ReachesAt; rw [hbyte]; sym_steps to 0x24; sym_branch hbhi
      · simp only [hxor, hlt35, ↓reduceIte, hgt27, hgt_f] at hbhi; cases hbhi
      · simp only [hxor, hlt35, ↓reduceIte]; sym_steps to 0x3c; sym_step; rw [jt_pc_0]
        sym_bind_regs rb1; refine reaches_drop_3rd ?_; sym_pack_post [rb1]; prove_cs
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_jt ?_
    sym_open_inv as ⟨rb1, hsp1, hx0_1, hcs1⟩; sym_open_inv [RustVecU8Own]
    have hr1 : rb1 = { rb1 with sp := rb0.sp - 32#64, x0 := rb0.x0 } := by cases rb1; subst hsp1 hx0_1; rfl
    rw [hr1]; sym_steps to 0x44; sym_branch hcap0
    · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0; subst hc0; simp only [↓reduceIte]
      sym_steps; sym_stack_free
      refine reaches_forget_vecHdr24 (rb0.x0 + 8#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo rb0.x0 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo (rb0.x0 + 32#64) 16 (by sep_frame; exact Entails.rfl) htail16 ?_
      refine reaches_merge_uninit rb0.x0 8 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit rb0.x0 32 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      unpack_cs hcs1; sym_ret
    · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcap0
      simp only [hc_ne, ↓reduceIte]
      refine reaches_forget_vec_data bufPtr cap strBytes (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x58; sym_stack_free
      refine reaches_forget_vecHdr24 (rb0.x0 + 8#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo rb0.x0 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo (rb0.x0 + 32#64) 16 (by sep_frame; exact Entails.rfl) htail16 ?_
      refine reaches_merge_uninit rb0.x0 8 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit rb0.x0 32 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_step; sym_bind_regs rbTail
      exact reaches_finish_tail_dealloc_raw m rb0 rbTail bufPtr cap physAvail slotsAvail
        (32 + m.freeStackNeed) (hdealloc bufPtr cap) hsp0 (by omega) rfl (by prove_cs) ⟨‹bufPtr ≠ 0#64›, rfl⟩ (by sep_frame)
  | sessionNotFound addrName tail =>
    cases addrName with
    | none =>
      dsimp only [SignalProtocolErrorValOwn]; sym_open_inv as ⟨hx0, _, htail40⟩; subst hx0
      sym_stack_alloc 32; sym_steps to 0x0c; sym_bind_regs rbInit
      have hs_jt := cli_spe_jt_19_const (onExit := onExit) hcode hro rb0 rbInit vecNoneNicheWord rfl (by prove_cs) (by decide) (by decide)
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_jt ?_
      sym_open_inv as ⟨rb1, hsp1, hcs1⟩; have hr1 : rb1 = { rb1 with sp := rb0.sp - 32#64 } := by cases rb1; subst hsp1; rfl
      rw [hr1]; sym_steps; sym_stack_free
      refine reaches_forget_niche_tail rb0.x0 _ 48 (by sep_frame; exact Entails.rfl) (by omega) ?_
      unpack_cs hcs1; sym_ret
    | some nameBytes =>
      dsimp only [SignalProtocolErrorValOwn]; sym_open_inv as ⟨hx0, _, htail24⟩; subst hx0
      sym_open_inv [RustVecU8Own]; sym_stack_alloc 32; sym_steps to 0x0c; sym_bind_regs rbInit
      by_cases hc0 : cap = 0
      · subst hc0; simp only [↓reduceIte]
        have hs_jt := cli_spe_jt_19_const (onExit := onExit) hcode hro rb0 rbInit 0#64 rfl (by prove_cs) (by decide) (by decide)
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_jt ?_
        sym_open_inv as ⟨rb1, hsp1, hcs1⟩; have hr1 : rb1 = { rb1 with sp := rb0.sp - 32#64 } := by cases rb1; subst hsp1; rfl
        rw [hr1]; sym_steps; sym_stack_free
        refine reaches_forget_vecHdr24 rb0.x0 _ _ _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo (rb0.x0 + 24#64) 24 (by sep_frame; exact Entails.rfl) htail24 ?_
        refine reaches_merge_uninit rb0.x0 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
        unpack_cs hcs1; sym_ret
      · simp only [hc0, ↓reduceIte]; obtain ⟨hlt35_f, hhi_f⟩ := spe_snf_some_flags (by omega) ‹cap < 2 ^ 63›
        have hs_jt : ReachesAt onExit (pl.atomAddr cliDropGlueSpeAtom.id + 0x0c#64)
            (pl.atomAddr cliDropGlueSpeAtom.id + 0x98#64)
            (ctx ∗ (regsOwn rbInit ∗ ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap)))
            (∃ₛ rb1, ⌜rb1.sp = rb0.sp - 32#64 ∧ rb1.x0 = rb0.x0 ∧ rb1.x1 = BitVec.ofNat 64 cap ∧ CsAboveX19 rb0 rb1⌝ ∗
              regsOwn rb1 ∗ ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap)) := by
          refine reaches_with_cli_jt_byte hro 19 (by decide) ?_; unfold ReachesAt; rw [cli_spe_jt_19_byte]
          sym_steps to 0x20; simp only [hlt35_f, decide_false, Bool.false_eq_true, ↓reduceIte]
          sym_steps to 0x3c; sym_step; rw [jt_pc_19]; sym_steps to 0x94; sym_branch _hbhi
          sym_bind_regs rb1; refine reaches_drop_3rd ?_; sym_pack_post [rb1]; prove_cs
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_jt ?_
        sym_open_inv as ⟨rb1, hsp1, hx0_1, hx1_1, hcs1⟩
        refine reaches_forget_vec_data bufPtr cap nameBytes (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_
        have hr1 : rb1 = { rb1 with sp := rb0.sp - 32#64, x0 := rb0.x0, x1 := BitVec.ofNat 64 cap } := by
          cases rb1; subst hsp1 hx0_1 hx1_1; rfl
        rw [hr1]; sym_steps to 0xa8; sym_stack_free
        refine reaches_forget_vecHdr24 rb0.x0 _ _ _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo (rb0.x0 + 24#64) 24 (by sep_frame; exact Entails.rfl) htail24 ?_
        refine reaches_merge_uninit rb0.x0 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
        sym_step; sym_bind_regs rbTail
        exact reaches_finish_tail_dealloc_raw m rb0 rbTail bufPtr cap physAvail slotsAvail
          (32 + m.freeStackNeed) (hdealloc bufPtr cap) hsp0 (by omega) rfl (by prove_cs) ⟨‹bufPtr ≠ 0#64›, rfl⟩ (by sep_frame)

private def hsDropSpeRemap : PlRemap where
  atoms := [
    (cliDropGlueSpeAtom.id, .atom handshakeDropGlueSpeAtom.id 0),
    (cliDropGlueSpeJtAtom.id, .atom handshakeDropGlueSpeJtAtom.id 0)
  ]

/-- Context-generic `drop_glue<SignalProtocolError>` contract for `handshakeDropGlueSpeAtom`,
transferred from `cli_drop_glue_spe_val_raw_ok` via `AutoCliTransfer` (`rfl_kernel`). -/
theorem handshake_drop_glue_spe_val_raw_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64)
    (rv : SpeRuntimeVal) (physAvail slotsAvail : Nat)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeDropGlueSpeAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded handshakeDropGlueSpeJtAtom pl)
    (hdealloc : ∀ ptr req, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req physAvail slotsAvail m.freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueSpeAtom.id) ctx
      (dropGlueSpeValSpec m.Heap m.Block selfPtr rv physAvail slotsAvail m.freeStackNeed) :=
  abiCallOk_of_twin_entry (m := hsDropSpeRemap) (aSrc := handshakeDropGlueSpeAtom)
    (aDst := cliDropGlueSpeAtom) (by rfl_kernel)
    (cli_drop_glue_spe_val_raw_ok (pl := hsDropSpeRemap.apply pl) (hsDropSpeRemap.liftMallocng m)
      selfPtr rv physAvail slotsAvail
      (hsDropSpeRemap.apply_no_veneers hno_ven)
      (ctx_codeAtomLoaded_of_checkTwin hcode (by rfl_kernel))
      (ctx_roDataAtomLoaded_of_checkTwin hro (by rfl_kernel))
      hdealloc)

theorem cli_drop_glue_spe_val_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64)
    (rv : SpeRuntimeVal) (physAvail slotsAvail : Nat) (hpl : CliStoresDropPlacement pl)
    (hctx : ctx ⊢ CliStoresDropLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueSpeAtom.id) ctx
      (dropGlueSpeValSpec m.Heap m.Block selfPtr rv physAvail slotsAvail m.freeStackNeed) :=
  cli_drop_glue_spe_val_raw_ok m selfPtr rv physAvail slotsAvail hpl.no_veneers
    (Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel))
    (fun ptr req => dealloc_no_refund_in_runtime_ctx m ptr req physAvail slotsAvail hpl hrt hm)

theorem handshake_drop_glue_spe_val_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64)
    (rv : SpeRuntimeVal) (physAvail slotsAvail : Nat) (hpl : CliStoresDropPlacement pl)
    (hctx : ctx ⊢ CliStoresDropLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueSpeAtom.id) ctx
      (dropGlueSpeValSpec m.Heap m.Block selfPtr rv physAvail slotsAvail m.freeStackNeed) :=
  handshake_drop_glue_spe_val_raw_ok m selfPtr rv physAvail slotsAvail hpl.no_veneers
    (Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel))
    (fun ptr req => dealloc_no_refund_in_runtime_ctx m ptr req physAvail slotsAvail hpl hrt hm)

@[expose] def dropGlueSpeAnySpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ SignalProtocolErrorAnyOwn block selfPtr .full ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 48 ∗ heap physAvail slotsAvail

#derive_abi_frames dropGlueSpeAnySpec

private theorem drop_glue_spe_any_of_val {onExit : ProcessOutcome → Prop} {entry selfPtr : BitVec 64}
    {ctx : SepProp} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {pa sa fn : Nat}
    (hval : ∀ rv, AbiCallOk onExit entry ctx (dropGlueSpeValSpec heap block selfPtr rv pa sa fn)) :
    AbiCallOk onExit entry ctx (dropGlueSpeAnySpec heap block selfPtr pa sa fn) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueSpeAnySpec]
  sym_open_inv [SignalProtocolErrorAnyOwn]
  have hcall := hval rv rb0 (32 + fn) hsp0 (Nat.le_refl _)
  dsimp only [dropGlueSpeValSpec] at hcall
  exact Reaches.mono_pre (by rw [pure_eq_true ‹rb0.x0 = selfPtr›]; sep_frame) hcall

theorem cli_drop_glue_spe_any_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64)
    (physAvail slotsAvail : Nat) (hpl : CliStoresDropPlacement pl)
    (hctx : ctx ⊢ CliStoresDropLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueSpeAtom.id) ctx
      (dropGlueSpeAnySpec m.Heap m.Block selfPtr physAvail slotsAvail m.freeStackNeed) :=
  drop_glue_spe_any_of_val fun rv =>
    cli_drop_glue_spe_val_atom_ok m selfPtr rv physAvail slotsAvail hpl hctx hrt hm

theorem handshake_drop_glue_spe_any_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64)
    (physAvail slotsAvail : Nat) (hpl : CliStoresDropPlacement pl)
    (hctx : ctx ⊢ CliStoresDropLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueSpeAtom.id) ctx
      (dropGlueSpeAnySpec m.Heap m.Block selfPtr physAvail slotsAvail m.freeStackNeed) :=
  drop_glue_spe_any_of_val fun rv =>
    handshake_drop_glue_spe_val_atom_ok m selfPtr rv physAvail slotsAvail hpl hctx hrt hm

@[expose] def dropGlueSpeSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (err : SignalProtocolError) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ SignalProtocolErrorOwn block selfPtr .full err ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 48 ∗ heap physAvail slotsAvail

private theorem drop_glue_spe_of_val {onExit : ProcessOutcome → Prop} {entry selfPtr : BitVec 64}
    {ctx : SepProp} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {err : SignalProtocolError} {pa sa fn : Nat}
    (hval : ∀ rv, AbiCallOk onExit entry ctx (dropGlueSpeValSpec heap block selfPtr rv pa sa fn)) :
    AbiCallOk onExit entry ctx (dropGlueSpeSpec heap block selfPtr err pa sa fn) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueSpeSpec]
  sym_open_inv [SignalProtocolErrorOwn]
  have hcall := hval rv rb0 (32 + fn) hsp0 (Nat.le_refl _)
  dsimp only [dropGlueSpeValSpec] at hcall
  exact Reaches.mono_pre (by rw [pure_eq_true ‹rb0.x0 = selfPtr›]; sep_frame) hcall

theorem cli_drop_glue_spe_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64)
    (err : SignalProtocolError) (physAvail slotsAvail : Nat) (hpl : CliStoresDropPlacement pl)
    (hctx : ctx ⊢ CliStoresDropLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueSpeAtom.id) ctx
      (dropGlueSpeSpec m.Heap m.Block selfPtr err physAvail slotsAvail m.freeStackNeed) :=
  drop_glue_spe_of_val fun rv =>
    cli_drop_glue_spe_val_atom_ok m selfPtr rv physAvail slotsAvail hpl hctx hrt hm

theorem handshake_drop_glue_spe_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64)
    (err : SignalProtocolError) (physAvail slotsAvail : Nat) (hpl : CliStoresDropPlacement pl)
    (hctx : ctx ⊢ CliStoresDropLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueSpeAtom.id) ctx
      (dropGlueSpeSpec m.Heap m.Block selfPtr err physAvail slotsAvail m.freeStackNeed) :=
  drop_glue_spe_of_val fun rv =>
    handshake_drop_glue_spe_val_atom_ok m selfPtr rv physAvail slotsAvail hpl hctx hrt hm

end LibsignalBinary.Proofs.Cli.StoresDropSpe
