/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttExtract -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKeccak
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpMatch
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttAbsorb
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttExtra
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttLoop
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejKp
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKeccak
meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpMatch
meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttExtract
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase

/-!
# ML-KEM-768 Incremental `SampleNTT` Helpers & `FromSeed` Loop Cut (`SampleNttDivInc768Aux`)

Shared rank-3 `SampleNTT` dichotomy (`RowTerm3`), `IncLoopMid` PC-oscillation, relocated branch
entry rules, `encapsulate1` wrapper byte shuffle, and `generate_keypair_compressed` column/refill
loop cut (`+0x2320 ↔ +0x237c`) for [LibsignalBinary](../../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768Aux

open Arm64 (leBytes32 leBytes64 leBytes128 word32OfBytesLE word128OfBytesLE)
open Arm64.Obj (RelocKind)
open Arm64.Process (ProcessOutcome)
open AtomSep (Entails MachineRegs Reaches SepNoStop SepPersistent SepProp StackBelow affine_elim
  codeAt decode_branchWord_b decode_branchWord_bl emp evalPureInstr?_branch_b evalPureInstr?_branch_bl
  extract_pers pers_and_eq_sepConj ptsTo ptsToUninit pure_sepConj_intro_left regsOwn sepAnd_intro
  sepConj_assoc sepConj_elim_left sepConj_elim_right sepConj_mono_left sepExists_intro sepExists_mono
  sepExists_sepConj_left)
open AtomSep.ObjLink (CodeAtom LinkPlacement RelocSite CodeAtomLoaded RODataAtomLoaded SingleRelocProp
  branchInRangeBV_iff codeAtomLoaded_word_singleReloc isStandaloneRelocOffset_of_kind relocSiteAt
  singleRelocRealizesWord singleRelocRealizesWord_iff)
open AtomSep.Pure (readSlice writeSlice readSlice_length writeSlice_length leBytes128_word128OfBytesLE)
open CryptoGames.MLKEM (Shake128SeedTerminates Shake128MatrixTerminates parseRej12Candidates shake128FirstBlocks bytesToPoly16)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (KeccakNeonLoadedCtx keccakRcAtom dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase (sAbs keccakF1600_permuteN)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs (csel_clampSampled clamp_eq256_of_not_blo clamp_eq256_of_bhs)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (generateKeypairAtom FromSeedPlacement FromSeedLoadedCtx
  FromSeedRoDataCtx FromSeedSampleRoCtx FromSeedCbdRoCtxA FromSeedCbdRoCtxB ctx_genKp ctx_keccakRc)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKeccak (kp6Regs kp6EntryStack kp6ExitStack step_kp6_loop kp7Regs kp7EntryStack kp7ExitStack step_kp7_loop)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpMatch (kpPullFastTac kpPermFastTac)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttAbsorb (kpS0 step_kp_absorb)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase (uninit_split_at ptsTo_uninit_len kpConstLowSlots kpConstHighSlots kpOuterRegs)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttExtra (KpRefillPre KpColDoneCont step_kp_clamp_c0_tail step_kp_sample_init step_kp_refill_one step_kp_refill_cut)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttExtract (kpRefillRegs kpRefillStack add_eq_hadd readReg64_gpr8 readReg64_gpr9 readReg64_gpr10 reaches_of_entails shift_end step_rej_chunks_kp_aligned)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttLoop (step_kp_shift_vecs step_kp_col_memcpy step_kp_backedge)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (generateKeypairAtom_len poly32Bytes poly32Bytes_length)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs (keccakAbsorb_shake128_seed34)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejKp (rejKpSubAtom codeAtomLoaded_rejKp_extra rejKpRegs)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (packHalfwordsLE rejChunksFoldPure clampSampled RejSlotRawInv RejSlotClampedInv shake128BlockAt_length parseRej12Candidates_shake128FirstBlocks_succ extra_lt_of_lt256)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (keccakF1600 keccakExtractRate keccakPermuteN shake128BlockAt)

local macro "drop_frame" : tactic => `(tactic| (sep_cancel; try exact affine_elim _))

/-! ## 1. Rank-3 Dichotomy, `IncLoopMid`, Relocated Entry Rules, & Pure Wrapper Helpers -/

@[expose] def RowTerm3 (rho : List (BitVec 8)) (i : Nat) : Prop :=
  ∀ j : Nat, j < 3 → Shake128SeedTerminates (rho ++ [BitVec.ofNat 8 i, BitVec.ofNat 8 j])
theorem exists_first_div_idx3 {rho : List (BitVec 8)} (hrho : rho.length = 32) (hdiv : ¬ Shake128MatrixTerminates rho 3) :
    (¬ RowTerm3 rho 0) ∨ (RowTerm3 rho 0 ∧ ¬ RowTerm3 rho 1) ∨ (RowTerm3 rho 0 ∧ RowTerm3 rho 1 ∧ ¬ RowTerm3 rho 2) := by
  by_cases h0 : RowTerm3 rho 0
  · by_cases h1 : RowTerm3 rho 1
    · by_cases h2 : RowTerm3 rho 2
      · exfalso; apply hdiv; intro i j hi hj; rw [List.take_of_length_le (by omega : rho.length ≤ 32)]
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> [exact h0 j hj; exact h1 j hj; exact h2 j hj]
      · exact Or.inr (Or.inr ⟨h0, h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h0, h1⟩)
  · exact Or.inl h0
theorem rowTerm3_witnesses {rho : List (BitVec 8)} {i : Nat} (ht : RowTerm3 rho i) :
    ∃ maxWit : Nat,
      (∃ w0 ≤ maxWit, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 i, 0#8]) (w0 + 3))).length) ∧
      (∃ w1 ≤ maxWit, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 i, 1#8]) (w1 + 3))).length) ∧
      (∃ w2 ≤ maxWit, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 i, 2#8]) (w2 + 3))).length) := by
  obtain ⟨w0, hw0⟩ := ht 0 (by decide); obtain ⟨w1, hw1⟩ := ht 1 (by decide); obtain ⟨w2, hw2⟩ := ht 2 (by decide)
  exact ⟨Nat.max w0 (Nat.max w1 w2), ⟨w0, Nat.le_max_left _ _, hw0⟩,
    ⟨w1, Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _), hw1⟩,
    ⟨w2, Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _), hw2⟩⟩
theorem false_of_not_rowTerm3_clamped256 {rho : List (BitVec 8)} {i extra : Nat}
    {hws0 hws1 hws2 : List (BitVec 16)} (hdiv : ¬ RowTerm3 rho i)
    (hcl0 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 i, 0#8]) (extra + 3))) 256 hws0)
    (hcl1 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 i, 1#8]) (extra + 3))) 256 hws1)
    (hcl2 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 i, 2#8]) (extra + 3))) 256 hws2) : False := by
  apply hdiv; intro j hj; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · exact ⟨extra, (hcl0.eq256_iff).mp rfl⟩
  · exact ⟨extra, (hcl1.eq256_iff).mp rfl⟩
  · exact ⟨extra, (hcl2.eq256_iff).mp rfl⟩
@[expose] def IncLoopMid (pc_mid pc_hdr : BitVec 64) (InvNext : SepProp) : SepProp :=
  ∃ₛ P_mid : SepProp, ⌜Reaches (fun _ => False) pc_mid P_mid (fun pc => ⌜pc = pc_hdr⌝ ∗ InvNext)⌝ ∗ P_mid
theorem reaches_cut_incLoopMid {pc_mid pc_hdr : BitVec 64} {P_mid InvNext : SepProp}
    (hrest : Reaches (fun _ => False) pc_mid P_mid (fun pc => ⌜pc = pc_hdr⌝ ∗ InvNext)) :
    Reaches (fun _ => False) pc_mid P_mid (fun pc => ⌜pc = pc_mid⌝ ∗ IncLoopMid pc_mid pc_hdr InvNext) := by
  refine Reaches.mono_pre (pure_sepConj_intro_left rfl ?_)
    (Reaches.refl_post (fun _ => False) pc_mid (fun pc => ⌜pc = pc_mid⌝ ∗ IncLoopMid pc_mid pc_hdr InvNext))
  unfold IncLoopMid; exact Entails.trans (pure_sepConj_intro_left hrest Entails.rfl)
    (sepExists_intro (fun Q => ⌜Reaches (fun _ => False) pc_mid Q (fun pc => ⌜pc = pc_hdr⌝ ∗ InvNext)⌝ ∗ Q) P_mid)
theorem reaches_back_incLoopMid {pc_mid pc_hdr : BitVec 64} {InvNext : SepProp} :
    Reaches (fun _ => False) pc_mid (IncLoopMid pc_mid pc_hdr InvNext) (fun pc => ⌜pc = pc_hdr⌝ ∗ InvNext) :=
  Reaches.exists_left fun _ => Reaches.pure_left id

theorem bv_add_ne_of_ne (base a b : BitVec 64) (hne : a ≠ b) : base + a ≠ base + b := fun h => hne (by bv_omega)
theorem bv64_sub_mod16 {a b : BitVec 64} (ha : a.toNat % 16 = 0) (hb : b.toNat % 16 = 0 := by decide) :
    (a - b).toNat % 16 = 0 := by have := a.isLt; have := b.isLt; bv_omega
theorem sp_toNat_sub_bnd {sp0 : BitVec 64} {n cap : Nat} (hcap : cap ≤ sp0.toNat) (hle : n ≤ cap)
    (hn : n < 2 ^ 64 := by decide) : (sp0 - BitVec.ofNat 64 n).toNat + n ≤ 2 ^ 64 := by
  have h0 := sp0.isLt; have hle_bv : BitVec.ofNat 64 n ≤ sp0 := by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; omega
  rw [BitVec.toNat_sub_of_le hle_bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; omega
theorem pers_entails_sepConj {ctx P Q : SepProp} [SepPersistent P] (hP : ctx ⊢ P) (hQ : ctx ⊢ Q) :
    ctx ⊢ P ∗ Q := by rw [← pers_and_eq_sepConj]; exact sepAnd_intro hP hQ
theorem reaches_demote_ptsTo {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} {P : SepProp} {post : BitVec 64 → SepProp}
    (hlen : bs.length = n) (h : Reaches onExit pc (ptsToUninit addr n ∗ P) post) : Reaches onExit pc (ptsTo addr .full bs ∗ P) post :=
  Reaches.bupd_left ((sepConj_mono_left P (ptsTo_uninit_len hlen)).trans (AtomSep.bupd_frame_r _ _)) h
theorem rate_eq_shake128BlockAt (rho : List (BitVec 8)) (c r extra : Nat) :
    keccakExtractRate 21 (keccakF1600 (keccakPermuteN (extra + 2) (sAbs rho c r))) =
      shake128BlockAt (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 r]) (extra + 3) := by rw [keccakF1600_permuteN]; rfl
theorem rej_refill_raw_inv {seed : List (BitVec 8)} {extra c_in : Nat} {hws : List (BitVec 16)}
    (hcl : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks seed (extra + 3))) c_in hws) :
    RejSlotRawInv (parseRej12Candidates (shake128FirstBlocks seed (extra + 4)))
      (rejChunksFoldPure (shake128BlockAt seed (extra + 3)) 7 c_in hws).1
      (rejChunksFoldPure (shake128BlockAt seed (extra + 3)) 7 c_in hws).2 := by
  have hst := RejSlotRawInv.step_chunks hcl.1 (shake128BlockAt seed (extra + 3)) 7 (by rw [shake128BlockAt_length])
  rw [List.take_of_length_le (by rw [shake128BlockAt_length]), ← parseRej12Candidates_shake128FirstBlocks_succ] at hst; exact hst
instance instSepNoStopKeccakNeonLoadedCtx (pl : LinkPlacement) : SepNoStop (KeccakNeonLoadedCtx pl) := by unfold KeccakNeonLoadedCtx; infer_instance
instance instSepNoStopFromSeedLoadedCtx (pl : LinkPlacement) : SepNoStop (FromSeedLoadedCtx pl) := by
  unfold FromSeedLoadedCtx FromSeedRoDataCtx FromSeedSampleRoCtx FromSeedCbdRoCtxA FromSeedCbdRoCtxB; infer_instance

private theorem reaches_singleReloc_word {onExit : ProcessOutcome → Prop} {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {r : RelocSite} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hrel : relocSiteAt atom.relocs off = some r)
    (hstand : AtomSep.ObjLink.isStandaloneRelocOffset atom off = true) (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hstep : ∀ wElf : BitVec 32,
      let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
      singleRelocRealizesWord atom.id pl pc off (word32OfBytesLE atom.bytes off) wElf r = true → pc.toNat % 4 = 0 →
      Reaches onExit pc ((codeAt pc (leBytes32 wElf) ∗ ctx) ∗ regsOwn rb ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ R) post := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  have hword := Entails.trans hctx (codeAtomLoaded_word_singleReloc hrel hstand halign_atom)
  have hdup : (ctx ∗ regsOwn rb ∗ R) ⊢ ∃ₛ wElf,
      ⌜SingleRelocProp atom.id pl pc off (word32OfBytesLE atom.bytes off) wElf r ∧ pc.toNat % 4 = 0⌝ ∗
      ((codeAt pc (leBytes32 wElf) ∗ ctx) ∗ regsOwn rb ∗ R) := by
    refine Entails.trans (extract_pers (Entails.trans (sepConj_elim_left ctx _) hword)) ?_
    rw [sepExists_sepConj_left]; refine sepExists_mono fun _ => ?_
    rw [sepConj_assoc, ← sepConj_assoc (codeAt pc _) ctx (regsOwn rb ∗ R)]; exact Entails.rfl
  exact Reaches.mono_pre hdup (Reaches.exists_left fun wElf => Reaches.pure_left fun ⟨hp, hal⟩ =>
    hstep wElf ((singleRelocRealizesWord_iff _ _ _ _ _ _ _).mpr hp) hal)

theorem step_atom_call26_enter {onExit : ProcessOutcome → Prop} {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {r : RelocSite} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hrel : relocSiteAt atom.relocs off = some r)
    (hkind : r.kind = RelocKind.call26 := by decide) (hadd : r.addend = 0 := by decide)
    (hndef : pl.isUndefWeakTarget r.target = false := by decide) (hven : pl.veneerAt atom.id off = none)
    (hw0 : (word32OfBytesLE atom.bytes off) &&& 0xfc000000#32 = 0x94000000#32 := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hcont : Reaches onExit (pl.targetBase r.target)
      (ctx ∗ regsOwn { rb with x30 := (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64 } ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ R) post := by
  refine reaches_singleReloc_word hctx hrel
    (isStandaloneRelocOffset_of_kind hrel (by rw [hkind]; decide) (by rw [hkind]; decide)
      (by rw [hkind]; decide) (by rw [hkind]; decide)
      (by rw [hkind]; decide) (by rw [hkind]; decide)) halign_atom fun wElf hsr hal => ?_
  have hres0 : pl.resolveTarget r.target r.addend = pl.targetBase r.target := by simp [LinkPlacement.resolveTarget, hadd]
  simp only [singleRelocRealizesWord, hkind, hndef, hven, hres0, Bool.false_eq_true, ↓reduceIte,
    Option.getD_none, Bool.and_eq_true, branchInRangeBV_iff, beq_iff_eq] at hsr
  rcases hsr with ⟨hrange, rfl⟩
  exact Reaches.step_pure_in_ctx (sepConj_elim_left _ ctx) hal (decode_branchWord_bl hw0 hrange)
    (evalPureInstr?_branch_bl _ _ rb) (Reaches.mono_pre (sepConj_mono_left _ (sepConj_elim_right _ ctx)) hcont)

theorem step_atom_jump26_enter {onExit : ProcessOutcome → Prop} {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {r : RelocSite} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hrel : relocSiteAt atom.relocs off = some r)
    (hkind : r.kind = RelocKind.jump26 := by decide) (hadd : r.addend = 0 := by decide)
    (hndef : pl.isUndefWeakTarget r.target = false := by decide) (hven : pl.veneerAt atom.id off = none)
    (hw0 : (word32OfBytesLE atom.bytes off) &&& 0xfc000000#32 = 0x14000000#32 := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hcont : Reaches onExit (pl.targetBase r.target) (ctx ∗ regsOwn rb ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ R) post := by
  refine reaches_singleReloc_word hctx hrel
    (isStandaloneRelocOffset_of_kind hrel (by rw [hkind]; decide) (by rw [hkind]; decide)
      (by rw [hkind]; decide) (by rw [hkind]; decide)
      (by rw [hkind]; decide) (by rw [hkind]; decide)) halign_atom fun wElf hsr hal => ?_
  have hres0 : pl.resolveTarget r.target r.addend = pl.targetBase r.target := by simp [LinkPlacement.resolveTarget, hadd]
  simp only [singleRelocRealizesWord, hkind, hndef, hven, hres0, Bool.false_eq_true, ↓reduceIte,
    Option.getD_none, Bool.and_eq_true, branchInRangeBV_iff, beq_iff_eq] at hsr
  rcases hsr with ⟨hrange, rfl⟩
  exact Reaches.step_pure_in_ctx (sepConj_elim_left _ ctx) hal (decode_branchWord_b hw0 hrange)
    (evalPureInstr?_branch_b _ _ rb) (Reaches.mono_pre (sepConj_mono_left _ (sepConj_elim_right _ ctx)) hcont)

theorem writeSlice_len_of_eq {bs patch : List (BitVec 8)} {off n : Nat}
    (hprev : bs.length = n) (hw : off + patch.length ≤ n) : (writeSlice bs off patch).length = n := by rw [writeSlice_length (hprev ▸ hw), hprev]
theorem trunc8_zext_getD0 {bs : List (BitVec 8)} (h : 1 ≤ bs.length) :
    (BitVec.zeroExtend 64 ((readSlice bs 0 1).getD 0 0#8)).truncate 8 = bs.getD 0 0#8 := by
  have htr : ∀ b : BitVec 8, (b.zeroExtend 64).truncate 8 = b := fun b => by
    apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hk]
  rw [htr]; rcases bs with _ | ⟨_, _⟩ <;> [simp at h; rfl]
private theorem leBytes128_w128_slice {bs : List (BitVec 8)} {off len k : Nat} (hb : off + len ≤ bs.length) (hk : k + 16 ≤ len) :
    leBytes128 (word128OfBytesLE (readSlice bs off len) k) = readSlice bs (off + k) 16 := by
  have := readSlice_length hb; rw [leBytes128_word128OfBytesLE (by omega)]; unfold readSlice
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
private theorem getElem?_readSlice {bs : List (BitVec 8)} {off len i : Nat} (hi : i < len) :
    (readSlice bs off len)[i]? = bs[off + i]? := by simp only [readSlice, List.getElem?_take, hi, ite_true, List.getElem?_drop]
private theorem getElem?_writeSlice {bs patch : List (BitVec 8)} {off i : Nat} (hw : off + patch.length ≤ bs.length) :
    (writeSlice bs off patch)[i]? = if off ≤ i ∧ i < off + patch.length then patch[i - off]? else bs[i]? := by
  have ht : (bs.take off).length = off := List.length_take_of_le (by omega)
  unfold writeSlice; rw [List.append_assoc, List.getElem?_append]
  by_cases h1 : i < off
  · simp only [show ¬ (off ≤ i ∧ i < off + patch.length) by omega, show i < (bs.take off).length by omega, ite_true, ite_false, List.getElem?_take_of_lt h1]
  · simp only [Nat.not_lt.mp h1, true_and, ht, show ¬ i < off from h1, ite_false, List.getElem?_append]
    by_cases h2 : i < off + patch.length
    · simp only [h2, show i - off < patch.length by omega, ite_true]
    · simp only [h2, show ¬ i - off < patch.length by omega, ite_false, List.getElem?_drop, show off + patch.length + (i - off - patch.length) = i by omega]
private theorem ws_out {bs patch : List (BitVec 8)} {off i : Nat} (hw : off + patch.length ≤ bs.length) (h : ¬ (off ≤ i ∧ i < off + patch.length)) :
    (writeSlice bs off patch)[i]? = bs[i]? := by rw [getElem?_writeSlice hw]; simp [h]
private theorem ws_in {bs patch : List (BitVec 8)} {off i : Nat} (hw : off + patch.length ≤ bs.length) (h : off ≤ i ∧ i < off + patch.length) :
    (writeSlice bs off patch)[i]? = patch[i - off]? := by rw [getElem?_writeSlice hw]; simp [h]

theorem wrap_shuffle_take32 (hdr64 stk0 : List (BitVec 8)) {b0 : BitVec 8}
    (hhdr : hdr64.length = 64) (hstk : stk0.length = 128) (hb0 : [b0] = [hdr64.getD 0 0#8]) :
    let q0_a := word128OfBytesLE (readSlice hdr64 16 32) 0; let q2_a := word128OfBytesLE (readSlice hdr64 16 32) 16
    let q1_a := word128OfBytesLE (readSlice hdr64 1 16) 0; let q0_b := word128OfBytesLE (readSlice hdr64 48 16) 0
    let s4 := writeSlice (writeSlice (writeSlice (writeSlice stk0 79 (leBytes128 q0_a))
      95 (leBytes128 q2_a)) 111 (leBytes128 q0_b)) 48 (leBytes128 q0_b ++ leBytes128 q1_a)
    let q0_c := word128OfBytesLE (readSlice s4 80 32) 0; let q1_c := word128OfBytesLE (readSlice s4 80 32) 16
    let s6 := writeSlice (writeSlice s4 0 [b0]) 33 (leBytes128 q1_c); let q1_d := word128OfBytesLE (readSlice s6 64 16) 0
    let s8 := writeSlice (writeSlice s6 17 (leBytes128 q0_c)) 1 (leBytes128 q1_d)
    s8.length = 128 ∧ s8.take 32 = hdr64.take 32 := by
  dsimp only
  set p0a := leBytes128 (word128OfBytesLE (readSlice hdr64 16 32) 0); set p2a := leBytes128 (word128OfBytesLE (readSlice hdr64 16 32) 16)
  set p1a := leBytes128 (word128OfBytesLE (readSlice hdr64 1 16) 0); set p0b := leBytes128 (word128OfBytesLE (readSlice hdr64 48 16) 0)
  have hp0a : p0a = readSlice hdr64 16 16 := leBytes128_w128_slice (by omega) (by decide)
  have hp1a : p1a = readSlice hdr64 1 16 := leBytes128_w128_slice (by omega) (by decide)
  have lp0a : p0a.length = 16 := AtomSep.Pure.leBytes128_length _; have lp2a : p2a.length = 16 := AtomSep.Pure.leBytes128_length _
  have lp1a : p1a.length = 16 := AtomSep.Pure.leBytes128_length _; have lp0b : p0b.length = 16 := AtomSep.Pure.leBytes128_length _
  have lp01 : (p0b ++ p1a).length = 32 := by rw [List.length_append, lp0b, lp1a]
  have lb0 : [b0].length = 1 := rfl
  set s1 := writeSlice stk0 79 p0a with hs1_d; have hs1 : s1.length = 128 := writeSlice_len_of_eq hstk (by omega)
  set s2 := writeSlice s1 95 p2a with hs2_d; have hs2 : s2.length = 128 := writeSlice_len_of_eq hs1 (by omega)
  set s3 := writeSlice s2 111 p0b with hs3_d; have hs3 : s3.length = 128 := writeSlice_len_of_eq hs2 (by omega)
  set s4 := writeSlice s3 48 (p0b ++ p1a) with hs4_d; have hs4 : s4.length = 128 := writeSlice_len_of_eq hs3 (by omega)
  set p0c := leBytes128 (word128OfBytesLE (readSlice s4 80 32) 0); set p1c := leBytes128 (word128OfBytesLE (readSlice s4 80 32) 16)
  have hp0c : p0c = readSlice s4 80 16 := leBytes128_w128_slice (by omega) (by decide)
  have lp0c : p0c.length = 16 := AtomSep.Pure.leBytes128_length _; have lp1c : p1c.length = 16 := AtomSep.Pure.leBytes128_length _
  set s5 := writeSlice s4 0 [b0] with hs5_d; have hs5 : s5.length = 128 := writeSlice_len_of_eq hs4 (by omega)
  set s6 := writeSlice s5 33 p1c with hs6_d; have hs6 : s6.length = 128 := writeSlice_len_of_eq hs5 (by omega)
  set p1d := leBytes128 (word128OfBytesLE (readSlice s6 64 16) 0)
  have hp1d : p1d = readSlice s6 64 16 := leBytes128_w128_slice (by omega) (by decide)
  have lp1d : p1d.length = 16 := AtomSep.Pure.leBytes128_length _
  set s7 := writeSlice s6 17 p0c with hs7_d; have hs7 : s7.length = 128 := writeSlice_len_of_eq hs6 (by omega)
  set s8 := writeSlice s7 1 p1d with hs8_d; have hs8 : s8.length = 128 := writeSlice_len_of_eq hs7 (by omega)
  refine ⟨hs8, List.ext_getElem? fun i => ?_⟩
  by_cases hi32 : i < 32
  · rw [List.getElem?_take_of_lt hi32, List.getElem?_take_of_lt hi32]
    by_cases h0 : i = 0
    · subst h0; rw [hs8_d, ws_out (by omega) (by omega), hs7_d, ws_out (by omega) (by omega),
          hs6_d, ws_out (by omega) (by omega), hs5_d, ws_in (by omega) (by omega), hb0]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < hdr64.length)]
    · by_cases h17 : i < 17
      · rw [hs8_d, ws_in (by omega) (by omega), hp1d, getElem?_readSlice (by omega), hs6_d, ws_out (by omega) (by omega),
            hs5_d, ws_out (by omega) (by omega), hs4_d, ws_in (by omega) (by omega),
            List.getElem?_append_right (by omega), lp0b, hp1a, getElem?_readSlice (by omega)]
        exact congrArg (hdr64[·]?) (by omega)
      · rw [hs8_d, ws_out (by omega) (by omega), hs7_d, ws_in (by omega) (by omega), hp0c, getElem?_readSlice (by omega),
            hs4_d, ws_out (by omega) (by omega), hs3_d, ws_out (by omega) (by omega),
            hs2_d, ws_out (by omega) (by omega), hs1_d, ws_in (by omega) (by omega), hp0a, getElem?_readSlice (by omega)]
        exact congrArg (hdr64[·]?) (by omega)
  · rw [List.getElem?_eq_none (by simp [hs8]; omega), List.getElem?_eq_none (by simp [hhdr]; omega)]

/-! ## 2. `FromSeed` Column Lemmas & Loop Cut (`+0x2320 ↔ +0x237c`) -/

private theorem kpS3_eq_permute2 {rho : List (BitVec 8)} (hrho : rho.length = 32) (c r : Nat) :
    keccakF1600 (keccakF1600 (keccakF1600 (kpS0 rho c r))) = keccakPermuteN (0 + 2) (sAbs rho c r) := by
  dsimp only [kpS0, sAbs]; rw [keccakAbsorb_shake128_seed34 hrho]; rfl

private theorem step_kp_refill_fuel_row {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fuel maxWit : Nat) (rbRef : MachineRegs) {sp : BitVec 64} {c extra c0 c1 c2 : Nat}
    {rho : List (BitVec 8)} {hws0 hws1 hws2 : List (BitVec 16)} {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hw0 : ∃ w0 ≤ maxWit, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 0#8]) (w0 + 3))).length)
    (hw1 : ∃ w1 ≤ maxWit, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 1#8]) (w1 + 3))).length)
    (hw2 : ∃ w2 ≤ maxWit, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 2#8]) (w2 + 3))).length)
    (hfuel : maxWit + 1 - extra ≤ fuel) (hlt : c0 < 256 ∨ c1 < 256 ∨ c2 < 256)
    (hcl0 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 0#8]) (extra + 3))) c0 hws0)
    (hcl1 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 1#8]) (extra + 3))) c1 hws1)
    (hcl2 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 2#8]) (extra + 3))) c2 hws2)
    (hdone : KpColDoneCont onExit pl sp c rho Q post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x2320#64)
      (KpRefillPre pl rbRef sp c extra c0 c1 c2 rho hws0 hws1 hws2 Q) post := by
  have hex_lt : extra < maxWit := by
    rcases hlt with hc0 | hc1 | hc2
    · rcases hw0 with ⟨w0, hw0_le, hw0_ge⟩; exact Nat.lt_of_lt_of_le (extra_lt_of_lt256 (hcl0.lt256_iff.mp hc0) hw0_ge) hw0_le
    · rcases hw1 with ⟨w1, hw1_le, hw1_ge⟩; exact Nat.lt_of_lt_of_le (extra_lt_of_lt256 (hcl1.lt256_iff.mp hc1) hw1_ge) hw1_le
    · rcases hw2 with ⟨w2, hw2_le, hw2_ge⟩; exact Nat.lt_of_lt_of_le (extra_lt_of_lt256 (hcl2.lt256_iff.mp hc2) hw2_ge) hw2_le
  cases fuel with
  | zero => omega
  | succ f =>
    exact step_kp_refill_one rbRef hsp hcl0 hcl1 hcl2 hdone
      fun rbNext c0' c1' c2' hws0' hws1' hws2' hlt' hcl0' hcl1' hcl2' =>
        step_kp_refill_fuel_row f maxWit rbNext hsp hw0 hw1 hw2 (by omega) hlt' hcl0' hcl1' hcl2' hdone

theorem step_kp_term_col_lt2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) (rbP : MachineRegs) {sp dst0 dst1 dst2 : BitVec 64}
    {remCap c dstOff : Nat} {rho : List (BitVec 8)} {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (hc : c < 2) (hrho : rho.length = 32) (hterm : RowTerm3 rho c) (hdst_off : dstOff = 0x0ed0 + 0x200 * c)
    (hdst0 : (sp + 0x0ed0#64) + ((BitVec.ofNat 64 c) <<< 9) = dst0) (hdst0_eq : dst0 = sp + BitVec.ofNat 64 dstOff)
    (hdst1 : dst0 + 0x0600#64 = dst1) (hdst2 : dst0 + 0x0c00#64 = dst2)
    (hnext : ∀ (rbN : MachineRegs) (bs0 bs1 bs2 : List (BitVec 8)),
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x02d0#64)
        (FromSeedLoadedCtx pl ∗ regsOwn (kpOuterRegs rbN pl sp (BitVec.ofNat 64 (c + 1))) ∗
          StackBelow sp remCap ∗ ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x0ed0#64)) ∗
          kpConstLowSlots sp ∗ kpConstHighSlots sp rho ∗ ptsToUninit (sp + 0x0b0#64) 0x0d0 ∗ ptsToUninit (sp + 0x1d0#64) 0x700 ∗
          ptsTo dst0 .full bs0 ∗ ptsTo dst1 .full bs1 ∗ ptsTo dst2 .full bs2 ∗ ptsToUninit (sp + 0x2730#64) 0x5e8 ∗
          ptsToUninit (sp + 0x4410#64) 1632 ∗ ptsToUninit (sp + 0x6cf0#64) 0x1f8 ∗ ptsToUninit (sp + 0x6ee8#64) 0x10 ∗
          ptsToUninit (sp + 0x7190#64) 16 ∗ ptsToUninit (sp + 0x71a0#64) 8 ∗ Q) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x02d0#64)
      (FromSeedLoadedCtx pl ∗ regsOwn (kpOuterRegs rbP pl sp (BitVec.ofNat 64 c)) ∗
        StackBelow sp remCap ∗ ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x0ed0#64)) ∗
        kpConstLowSlots sp ∗ kpConstHighSlots sp rho ∗ ptsToUninit (sp + 0x0b0#64) 0x0d0 ∗ ptsToUninit (sp + 0x1d0#64) 0x700 ∗
        ptsToUninit dst0 512 ∗ ptsToUninit dst1 512 ∗ ptsToUninit dst2 512 ∗ ptsToUninit (sp + 0x2730#64) 0x5e8 ∗
        ptsToUninit (sp + 0x4410#64) 1632 ∗ ptsToUninit (sp + 0x6cf0#64) 0x1f8 ∗ ptsToUninit (sp + 0x6ee8#64) 0x10 ∗
        ptsToUninit (sp + 0x7190#64) 16 ∗ ptsToUninit (sp + 0x71a0#64) 8 ∗ Q) post := by
  obtain ⟨maxWit, hw0, hw1, hw2⟩ := rowTerm3_witnesses hterm
  let Rest0 := ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x0ed0#64)) ∗
    ptsToUninit dst0 512 ∗ ptsToUninit dst1 512 ∗ ptsToUninit dst2 512 ∗ ptsToUninit (sp + 0x6ee8#64) 0x10 ∗ Q
  let FrameQ := StackBelow sp remCap ∗ Rest0
  have hdone_col : KpColDoneCont onExit pl sp c rho FrameQ post := by
    intro rbDone _ hws0 hws1 hws2 hspD hx1D _ _ hx21D hx22D hx23D hx24D _ hx26D hx27D hx28D hx29D hcl0 hcl1 hcl2
    let p0 := bytesToPoly16 ((packHalfwordsLE hws0).take 512); let p1 := bytesToPoly16 ((packHalfwordsLE hws1).take 512); let p2 := bytesToPoly16 ((packHalfwordsLE hws2).take 512)
    kp_free_range sp 0x7190 0x71a8; rw [uninit_split_at sp 0x7190 16 8]; dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat, FrameQ, Rest0]
    refine reaches_of_entails
      (step_kp_shift_vecs rbDone hsp16 hspD hx1D hx22D hx26D hx27D hx28D hx29D hx21D hx23D hx24D
        hcl0.1.1 hcl1.1.1 hcl2.1.1 fun rbS hspS hx1S hx19S hx21S hx22S hx23S hx24S hx26S hx27S hx28S hx29S => ?_)
      (by sep_cancel; exact Entails.rfl)
    have hu2730 := uninit_split_at sp 0x2730 520 992
    have hu6cf0 := (uninit_split_at sp 0x6cf0 0x1f8 0x10).symm
    have hu4a20 := uninit_split_at sp 0x4a20 8 72
    dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hu2730 hu6cf0 hu4a20
    kp_pull_fast (ptsToUninit (sp + 0x2730#64) 0x5e8); rw [hu2730]
    kp_pull_fast (ptsToUninit (sp + 0x6cf0#64) 0x1f8 ∗ ptsToUninit (sp + 0x6ee8#64) 0x10); rw [hu6cf0]
    kp_pull_fast (ptsToUninit (sp + 0x4a20#64) 80); rw [hu4a20]
    refine reaches_of_entails
      (step_kp_col_memcpy (remCap := remCap) hpl rbS hsp16 hsp_bnd hdst_off (by omega) hdst0 hdst0_eq hdst1 hdst2
        (poly32Bytes_length (PolyVec128 p0)) (poly32Bytes_length (PolyVec128 p1)) (poly32Bytes_length (PolyVec128 p2))
        hspS hx1S hx19S hx21S hx22S hx23S hx24S hx26S hx27S hx28S hx29S
        fun rbB hspB hx1B hx21B hx23B hx24B hx26B hx27B hx28B hx29B => ?_)
      (by sep_cancel; exact Entails.rfl)
    kp_pull_fast (ptsTo (sp + 0x4420#64) .full _); refine reaches_demote_ptsTo (poly32Bytes_length _) ?_
    kp_pull_fast (ptsTo (sp + 0x4620#64) .full _); refine reaches_demote_ptsTo (poly32Bytes_length _) ?_
    kp_pull_fast (ptsTo (sp + 0x4820#64) .full _); refine reaches_demote_ptsTo (poly32Bytes_length _) ?_
    have hu4410 : ptsToUninit (sp + 0x4410#64) 1632 =
        (ptsToUninit (sp + 0x4410#64) 16 ∗ ptsToUninit (sp + 0x4420#64) 512 ∗ ptsToUninit (sp + 0x4620#64) 512 ∗
         ptsToUninit (sp + 0x4820#64) 512 ∗ ptsToUninit (sp + 0x4a20#64) 8 ∗ ptsToUninit (sp + 0x4a28#64) 72) := by
      rw [uninit_split_at sp 0x4410 16 1616, uninit_split_at sp 0x4420 512 1104, uninit_split_at sp 0x4620 512 592,
          uninit_split_at sp 0x4820 512 80, uninit_split_at sp 0x4a20 8 72]
    kp_pull_fast (ptsToUninit (sp + 0x2730#64) 520 ∗ ptsToUninit (sp + 0x2938#64) 992); rw [← hu2730]
    kp_pull_fast (ptsToUninit (sp + 0x6cf0#64) 520); rw [← hu6cf0]
    refine reaches_of_entails
      (step_kp_backedge (Q := ?_) rbB hsp16 (by omega) hspB hx1B hx21B hx23B hx24B hx26B hx27B hx28B hx29B
        (fun _ rbN => ?_) (fun h2 => absurd h2 (by omega))) ?_
    rotate_right 1; · sep_cancel; exact Entails.rfl
    exact Reaches.mono_pre (by rw [hu4410]; drop_frame)
      (hnext rbN (poly32Bytes (PolyVec128 p0)) (poly32Bytes (PolyVec128 p1)) (poly32Bytes (PolyVec128 p2)))
  have hm2730 : ptsToUninit (sp + 0x2730#64) 0x5e8 =
      (ptsToUninit (sp + 0x2730#64) 0x518 ∗ ptsToUninit (sp + 0x2c48#64) 0x0d0) := uninit_split_at sp 0x2730 0x518 0x0d0
  sep_rw [hm2730]
  refine Reaches.mono_pre (by dsimp only [Rest0]; kp_perm_fast)
    (step_kp_absorb (remCap := remCap) (rbP := rbP) (Rest := ptsToUninit (sp + 0x2730#64) 0x518 ∗ ptsToUninit (sp + 0x6cf0#64) 0x1f8 ∗ Rest0)
      hpl hsp16 hsp_bnd (by omega) fun rb5 rbS5 hrb5 => ?_)
  kp_pull_fast (ptsToUninit (sp + 0x2730#64) 0x518 ∗ ptsToUninit (sp + 0x2c48#64) 0x0d0); rw [← hm2730]
  refine Reaches.mono_pre (by dsimp only [FrameQ, Rest0]; kp_perm_fast)
    (step_kp_sample_init (Q := ptsToUninit (sp + 0x6cf0#64) 0x1f8 ∗ FrameQ) rb5 rbS5 hsp16 hsp_bnd (by omega) hrho hrb5
      (fun rbD hws0 hws1 hws2 hsp' hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hc0 hc1 hc2 =>
        Reaches.mono_pre (by dsimp only [FrameQ, Rest0]; kp_perm_fast)
          (hdone_col rbD 0 hws0 hws1 hws2 hsp' hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hc0 hc1 hc2))
      fun rbRef c0 c1 c2 hws0 hws1 hws2 hlt hcl0 hcl1 hcl2 => ?_)
  rw [kpS3_eq_permute2 hrho c 0, kpS3_eq_permute2 hrho c 1, kpS3_eq_permute2 hrho c 2]
  exact Reaches.mono_pre (by dsimp only [KpRefillPre, FrameQ, Rest0]; kp_perm_fast)
    (step_kp_refill_fuel_row (Q := FrameQ) (maxWit + 1) maxWit rbRef hsp16 hw0 hw1 hw2 (Nat.le_refl _) hlt hcl0 hcl1 hcl2 hdone_col)

def KpLoopInv (pl : LinkPlacement) (sp : BitVec 64) (rho : List (BitVec 8))
    (Q : SepProp) (c extra : Nat) : SepProp :=
  ∃ₛ (rbRef : MachineRegs) (c0 c1 c2 : Nat) (hws0 hws1 hws2 : List (BitVec 16)),
    ⌜RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 0#8]) (extra + 3))) c0 hws0 ∧
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 1#8]) (extra + 3))) c1 hws1 ∧
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 2#8]) (extra + 3))) c2 hws2⌝ ∗
    KpRefillPre pl rbRef sp c extra c0 c1 c2 rho hws0 hws1 hws2 Q

private theorem pack_kpLoopInv {pl : LinkPlacement} {sp : BitVec 64} {rho : List (BitVec 8)}
    {Q : SepProp} {c extra c0 c1 c2 : Nat} {rbRef : MachineRegs} {hws0 hws1 hws2 : List (BitVec 16)}
    (hcl0 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 0#8]) (extra + 3))) c0 hws0)
    (hcl1 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 1#8]) (extra + 3))) c1 hws1)
    (hcl2 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, 2#8]) (extra + 3))) c2 hws2) :
    Reaches (fun _ => False) (pl.atomAddr generateKeypairAtom.id + 0x2320#64)
      (KpRefillPre pl rbRef sp c extra c0 c1 c2 rho hws0 hws1 hws2 Q)
      (fun pc => ⌜pc = pl.atomAddr generateKeypairAtom.id + 0x2320#64⌝ ∗ KpLoopInv pl sp rho Q c extra) := by
  refine Reaches.mono_pre (pure_sepConj_intro_left rfl ?_)
    (Reaches.refl_post (fun _ => False) (pl.atomAddr generateKeypairAtom.id + 0x2320#64)
      (fun pc => ⌜pc = pl.atomAddr generateKeypairAtom.id + 0x2320#64⌝ ∗ KpLoopInv pl sp rho Q c extra))
  unfold KpLoopInv
  refine Entails.trans ?_ (sepExists_intro _ rbRef); refine Entails.trans ?_ (sepExists_intro _ c0)
  refine Entails.trans ?_ (sepExists_intro _ c1); refine Entails.trans ?_ (sepExists_intro _ c2)
  refine Entails.trans ?_ (sepExists_intro _ hws0); refine Entails.trans ?_ (sepExists_intro _ hws1)
  refine Entails.trans ?_ (sepExists_intro _ hws2); exact pure_sepConj_intro_left ⟨hcl0, hcl1, hcl2⟩ Entails.rfl

theorem step_kp_div_col_enter {pl : LinkPlacement} (hpl : FromSeedPlacement pl)
    (rbP : MachineRegs) {sp : BitVec 64} {remCap c : Nat} {rho : List (BitVec 8)} {Q : SepProp}
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (hc : c < 3) (hrho : rho.length = 32) (hdiv : ¬ RowTerm3 rho c) :
    Reaches (fun _ => False) (pl.atomAddr generateKeypairAtom.id + 0x02d0#64)
      (FromSeedLoadedCtx pl ∗ regsOwn (kpOuterRegs rbP pl sp (BitVec.ofNat 64 c)) ∗
        StackBelow sp remCap ∗ kpConstLowSlots sp ∗ kpConstHighSlots sp rho ∗
        ptsToUninit (sp + 0x0b0#64) 0x0d0 ∗ ptsToUninit (sp + 0x1d0#64) 0x700 ∗
        ptsToUninit (sp + 0x2730#64) 0x5e8 ∗ ptsToUninit (sp + 0x4410#64) 1632 ∗
        ptsToUninit (sp + 0x6cf0#64) 0x1f8 ∗ ptsToUninit (sp + 0x7190#64) 16 ∗ ptsToUninit (sp + 0x71a0#64) 8 ∗ Q)
      (fun pc => ⌜pc = pl.atomAddr generateKeypairAtom.id + 0x2320#64⌝ ∗ KpLoopInv pl sp rho emp c 0) := by
  have hm2730 : ptsToUninit (sp + 0x2730#64) 0x5e8 =
      (ptsToUninit (sp + 0x2730#64) 0x518 ∗ ptsToUninit (sp + 0x2c48#64) 0x0d0) := uninit_split_at sp 0x2730 0x518 0x0d0
  sep_rw [hm2730]
  refine Reaches.mono_pre (by drop_frame)
    (step_kp_absorb (rbP := rbP) (Rest := ptsToUninit (sp + 0x2730#64) 0x518 ∗ ptsToUninit (sp + 0x6cf0#64) 0x1f8)
      hpl hsp16 hsp_bnd hc fun rb5 rbS5 hrb5 => ?_)
  kp_pull_fast (ptsToUninit (sp + 0x2730#64) 0x518 ∗ ptsToUninit (sp + 0x2c48#64) 0x0d0); rw [← hm2730]
  refine Reaches.mono_pre (by drop_frame)
    (step_kp_sample_init (Q := ptsToUninit (sp + 0x6cf0#64) 0x1f8) rb5 rbS5 hsp16 hsp_bnd hc hrho hrb5
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc0 hc1 hc2 =>
        False.elim (false_of_not_rowTerm3_clamped256 hdiv hc0 hc1 hc2))
      fun rbRef c0 c1 c2 hws0 hws1 hws2 _ hcl0 hcl1 hcl2 => ?_)
  rw [kpS3_eq_permute2 hrho c 0, kpS3_eq_permute2 hrho c 1, kpS3_eq_permute2 hrho c 2]
  exact Reaches.mono_pre (by dsimp only [KpRefillPre]; drop_frame) (pack_kpLoopInv (Q := emp) hcl0 hcl1 hcl2)

theorem kp_loop_mid {pl : LinkPlacement} {sp : BitVec 64} {rho : List (BitVec 8)}
    {Q : SepProp} {c : Nat} (hsp : sp.toNat % 16 = 0) (hdiv : ¬ RowTerm3 rho c) (extra : Nat) :
    Reaches (fun _ => False) (pl.atomAddr generateKeypairAtom.id + 0x2320#64)
      (KpLoopInv pl sp rho Q c extra)
      (fun pc => ⌜pc = pl.atomAddr generateKeypairAtom.id + 0x237c#64⌝ ∗
        IncLoopMid (pl.atomAddr generateKeypairAtom.id + 0x237c#64)
          (pl.atomAddr generateKeypairAtom.id + 0x2320#64) (KpLoopInv pl sp rho Q c (extra + 1))) := by
  conv in KpLoopInv pl sp rho Q c extra => unfold KpLoopInv
  refine Reaches.exists_left fun rbRef => Reaches.exists_left fun c0 => Reaches.exists_left fun c1 =>
    Reaches.exists_left fun c2 => Reaches.exists_left fun hws0 => Reaches.exists_left fun hws1 =>
    Reaches.exists_left fun hws2 => Reaches.pure_left fun ⟨hcl0, hcl1, hcl2⟩ => ?_
  exact step_kp_refill_cut rbRef hsp hcl0 hcl1 hcl2 fun _ hrest => reaches_cut_incLoopMid (hrest _
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc0 hc1 hc2 => False.elim (false_of_not_rowTerm3_clamped256 hdiv hc0 hc1 hc2))
    fun _ _ _ _ _ _ _ _ hc0 hc1 hc2 => pack_kpLoopInv hc0 hc1 hc2)

end LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768Aux
