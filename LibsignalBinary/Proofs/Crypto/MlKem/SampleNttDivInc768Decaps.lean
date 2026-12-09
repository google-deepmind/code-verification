/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps
import LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeSelect
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDec
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Decode
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Keccak
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUSer
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNtt
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttRefill
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttInit
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttSponge
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttUnpack
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768Aux
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDec
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Keccak
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttInit
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttSponge
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttUnpack
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase

/-!
# ML-KEM-768 `decapsulate_compressed_key` `SampleNTT` Divergence (`SampleNttDivInc768Decaps`)

Proves `AtomSep.ExecAt.stop_diverge_loop` non-termination at `pl.symAddr mlkemDecapsSym`
(`step_decaps_diverge_execAt_of_onStop`) for [LibsignalBinary](../../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768Decaps

open Arm64 (State Steps Program leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac Entails ExecAt MachineRegs Reaches Reaches_ptsTo_va_bound SepNoStop SepProp
  StackBelow affine_elim emp pers_dup ptsTo ptsToUninit pure_sepConj_intro_left regsOwn
  sepConj_assoc sepConj_elim_right sepConj_mono_left sepConj_mono_right sepExists_intro stopAllowed)
open AtomSep.ExecAt (stop_diverge_loop)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.MLKEM (Mlkem768DecapsTerminates)
open LibsignalBinary.Proofs.Crypto.Spec (mlkemDecapsSym)
open LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps (ConstantTimeOpsCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeSelect (IsNonZeroCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon (keccak_neon_holds)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (decapsulateWrapperAtom decapsulateNeonAtom zetasAtom
  Decaps768Placement Decaps768LoadedCtx Decaps768RodataCtx Decaps768Rodata8Ctx Decaps768RodataMisc16Ctx
  Decaps768RodataCbdCtx decapsulateNeonAtom_len poly16ToBytes poly16ToBytes_length)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure (decapsCtx_neonCode)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Decode (DecapsDecodeSpills DecapsDecodeUninit step_decaps_decode)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDec (step_cpaDec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUSer (decapsUninitSizes decaps_uninit_eq_sizes reaches_frame)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Keccak (dec6Regs dec6EntryStack dec6ExitStack step_dec6_loop dec7Regs dec7EntryStack dec7ExitStack step_dec7_loop)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttInit (add_eq_hadd readReg64_gpr9 readReg64_gpr10 readReg64_gpr11 hx23_norm1 reaches_of_entails step_clamp_c0_tail step_rej_chunks_ed_aligned step_sample_init)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttSponge (decapsSampleConstSlots decapsOuterRegs decaps_ctx_rc step_sample_sponge6)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttUnpack (sampleRefillRegs sampleRefillStack)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNtt (step_sample_setup step_row_copy)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttRefill (DecapsRefillPre DecapsRowDoneCont step_sample_refill_cut)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase (sAbs keccakF1600_permuteN)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs (csel_clampSampled clamp_lt256_of_blo clamp_eq256_of_not_blo clamp_eq256_of_bhs clamp_lt256_of_not_bhs)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase (uninit_split_at)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768Aux (RowTerm3 exists_first_div_idx3 rowTerm3_witnesses false_of_not_rowTerm3_clamped256 IncLoopMid reaches_cut_incLoopMid reaches_back_incLoopMid bv_add_ne_of_ne rate_eq_shake128BlockAt rej_refill_raw_inv step_atom_jump26_enter)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDec (rejEncDecSubAtom codeAtomLoaded_rejDec_extra rejEncDecRegs)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (packHalfwordsLE rejChunksFoldPure clampSampled RejSlotRawInv RejSlotClampedInv shake128BlockAt_length extra_lt_of_lt256)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (keccakF1600 keccakPermuteN shake128BlockAt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem (shake128FirstBlocks parseRej12Candidates Shake128MatrixTerminates)

local macro "drop_frame" : tactic => `(tactic| (sep_cancel; try exact affine_elim _))

private instance (pl : LinkPlacement) : SepNoStop (ConstantTimeOpsCtx pl) := by unfold ConstantTimeOpsCtx IsNonZeroCtx; infer_instance
private instance (pl : LinkPlacement) : SepNoStop (Decaps768RodataCtx pl) := by
  unfold Decaps768RodataCtx Decaps768Rodata8Ctx Decaps768RodataMisc16Ctx Decaps768RodataCbdCtx; infer_instance
instance instSepNoStopDecaps768LoadedCtx (pl : LinkPlacement) : SepNoStop (Decaps768LoadedCtx pl) := by unfold Decaps768LoadedCtx; infer_instance

/-! ## 1. `Decaps768` Refill Loop Invariant (`DecapsLoopInv`) -/

private def DecapsLoopInv (pl : LinkPlacement) (sp : BitVec 64) (rho : List (BitVec 8)) (Q : SepProp) (r extra : Nat) : SepProp :=
  ∃ₛ (rbRef : MachineRegs) (c0 c1 c2 : Nat) (hws0 hws1 hws2 : List (BitVec 16)),
    ⌜RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3))) c0 hws0 ∧
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3))) c1 hws1 ∧
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3))) c2 hws2⌝ ∗
    DecapsRefillPre pl rbRef sp r extra c0 c1 c2 rho hws0 hws1 hws2 Q

private theorem pack_decapsLoopInv {pl : LinkPlacement} {sp : BitVec 64} {r extra c0 c1 c2 : Nat}
    {rho : List (BitVec 8)} {Q : SepProp} {rbRef : MachineRegs} {hws0 hws1 hws2 : List (BitVec 16)}
    (hcl0 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3))) c0 hws0)
    (hcl1 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3))) c1 hws1)
    (hcl2 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3))) c2 hws2) :
    Reaches (fun _ => False) (pl.atomAddr decapsulateNeonAtom.id + 0x6380#64) (DecapsRefillPre pl rbRef sp r extra c0 c1 c2 rho hws0 hws1 hws2 Q)
      (fun pc => ⌜pc = pl.atomAddr decapsulateNeonAtom.id + 0x6380#64⌝ ∗ DecapsLoopInv pl sp rho Q r extra) := by
  refine Reaches.mono_pre (pure_sepConj_intro_left rfl ?_)
    (Reaches.refl_post (fun _ => False) (pl.atomAddr decapsulateNeonAtom.id + 0x6380#64)
      (fun pc => ⌜pc = pl.atomAddr decapsulateNeonAtom.id + 0x6380#64⌝ ∗ DecapsLoopInv pl sp rho Q r extra))
  unfold DecapsLoopInv
  refine Entails.trans ?_ (sepExists_intro _ rbRef); refine Entails.trans ?_ (sepExists_intro _ c0)
  refine Entails.trans ?_ (sepExists_intro _ c1); refine Entails.trans ?_ (sepExists_intro _ c2)
  refine Entails.trans ?_ (sepExists_intro _ hws0); refine Entails.trans ?_ (sepExists_intro _ hws1)
  refine Entails.trans ?_ (sepExists_intro _ hws2); exact pure_sepConj_intro_left ⟨hcl0, hcl1, hcl2⟩ Entails.rfl

private theorem decaps_loop_mid {pl : LinkPlacement} {sp : BitVec 64} {r : Nat}
    {rho : List (BitVec 8)} {Q : SepProp} (hsp : sp.toNat % 16 = 0) (hdiv : ¬ RowTerm3 rho r) (extra : Nat) :
    Reaches (fun _ => False) (pl.atomAddr decapsulateNeonAtom.id + 0x6380#64) (DecapsLoopInv pl sp rho Q r extra)
      (fun pc => ⌜pc = pl.atomAddr decapsulateNeonAtom.id + 0x63e0#64⌝ ∗
        IncLoopMid (pl.atomAddr decapsulateNeonAtom.id + 0x63e0#64) (pl.atomAddr decapsulateNeonAtom.id + 0x6380#64) (DecapsLoopInv pl sp rho Q r (extra + 1))) := by
  conv in DecapsLoopInv pl sp rho Q r extra => unfold DecapsLoopInv
  refine Reaches.exists_left fun rbRef => Reaches.exists_left fun c0 => Reaches.exists_left fun c1 =>
    Reaches.exists_left fun c2 => Reaches.exists_left fun hws0 => Reaches.exists_left fun hws1 =>
    Reaches.exists_left fun hws2 => Reaches.pure_left fun ⟨hcl0, hcl1, hcl2⟩ => ?_
  exact step_sample_refill_cut rbRef hsp hcl0 hcl1 hcl2 fun _ hrest => reaches_cut_incLoopMid (hrest _
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc0 hc1 hc2 => False.elim (false_of_not_rowTerm3_clamped256 hdiv hc0 hc1 hc2))
    fun _ _ _ _ _ _ _ _ hc0 hc1 hc2 => pack_decapsLoopInv hc0 hc1 hc2)

private theorem decaps_refill_fuel_row {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (fuel maxWit : Nat) (rbRef : MachineRegs) {sp : BitVec 64} {r extra c0 c1 c2 : Nat}
    {rho : List (BitVec 8)} {hws0 hws1 hws2 : List (BitVec 16)} {Q : SepProp} {post : BitVec 64 → SepProp} (hsp : sp.toNat % 16 = 0)
    (hw0 : ∃ w0 ≤ maxWit, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (w0 + 3))).length)
    (hw1 : ∃ w1 ≤ maxWit, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (w1 + 3))).length)
    (hw2 : ∃ w2 ≤ maxWit, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (w2 + 3))).length)
    (hfuel : maxWit + 1 - extra ≤ fuel) (hlt : c0 < 256 ∨ c1 < 256 ∨ c2 < 256)
    (hcl0 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3))) c0 hws0)
    (hcl1 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3))) c1 hws1)
    (hcl2 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3))) c2 hws2)
    (hdone : DecapsRowDoneCont onExit pl sp r rho Q post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x6380#64) (DecapsRefillPre pl rbRef sp r extra c0 c1 c2 rho hws0 hws1 hws2 Q) post := by
  have hex_lt : extra < maxWit := by
    rcases hlt with hc0 | hc1 | hc2
    · rcases hw0 with ⟨w0, hw0_le, hw0_ge⟩; exact Nat.lt_of_lt_of_le (extra_lt_of_lt256 (hcl0.lt256_iff.mp hc0) hw0_ge) hw0_le
    · rcases hw1 with ⟨w1, hw1_le, hw1_ge⟩; exact Nat.lt_of_lt_of_le (extra_lt_of_lt256 (hcl1.lt256_iff.mp hc1) hw1_ge) hw1_le
    · rcases hw2 with ⟨w2, hw2_le, hw2_ge⟩; exact Nat.lt_of_lt_of_le (extra_lt_of_lt256 (hcl2.lt256_iff.mp hc2) hw2_ge) hw2_le
  cases fuel with
  | zero => omega
  | succ f =>
    exact step_sample_refill_cut rbRef hsp hcl0 hcl1 hcl2 fun _ hrest => hrest post hdone fun rbNext c0' c1' c2' hws0' hws1' hws2' hlt' hcl0' hcl1' hcl2' =>
      decaps_refill_fuel_row f maxWit rbNext hsp hw0 hw1 hw2 (by omega) hlt' hcl0' hcl1' hcl2' hdone

/-! ## 2. Terminating Prefix Rows (`r < 2`), Entry (`mlkemDecapsSym -> +0x42f4`), & `stop_diverge_loop` -/

set_option maxHeartbeats 1600000 in
attribute [local irreducible] PolyVec128 dualLane keccakF1600 sAbs in
private theorem step_decaps_term_row_lt2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (rbP : MachineRegs) {sp rowBase : BitVec 64} {r : Nat}
    {rho : List (BitVec 8)} {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hr : r < 2) (hrho : rho.length = 32) (hterm : RowTerm3 rho r)
    (hrowBase : rowBase = sp + BitVec.ofNat 64 (0x34d0 + 0x600 * r))
    (hcont : ∀ rbNext : MachineRegs, Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x42f4#64)
      (Decaps768LoadedCtx pl ∗ regsOwn (decapsOuterRegs rbNext pl sp (BitVec.ofNat 64 (r + 1))) ∗
        decapsSampleConstSlots sp rho ∗ ptsToUninit (sp + 0x260#64) 0x6f0 ∗ ptsToUninit (sp + 0x16b0#64) 0x660 ∗
        ptsToUninit (sp + 0x4b60#64) 0x18 ∗ ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ Q) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x42f4#64)
      (Decaps768LoadedCtx pl ∗ regsOwn (decapsOuterRegs rbP pl sp (BitVec.ofNat 64 r)) ∗
        decapsSampleConstSlots sp rho ∗ ptsToUninit (sp + 0x260#64) 0x6f0 ∗ ptsToUninit (sp + 0x16b0#64) 0x660 ∗
        ptsToUninit (sp + 0x4b60#64) 0x18 ∗ ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ ptsToUninit (sp + 0x5800#64) 0x5e8 ∗
        ptsToUninit rowBase 0x600 ∗ Q) post := by
  obtain ⟨maxWit, hw0, hw1, hw2⟩ := rowTerm3_witnesses hterm
  have hdone : DecapsRowDoneCont onExit pl sp r rho (ptsToUninit rowBase 0x600 ∗ Q) post := by
    intro rbDone exD hws0 hws1 hws2 hspD hx8D hx19D hx20D hx21D hx22D hx23D hx24D hx25D hx26D hx27D hx28D hx29D hc0 hc1 hc2
    exact Reaches.mono_pre (by drop_frame)
      (step_row_copy (rowBase := rowBase) (r := r) (extra := exD)
        (Q := ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ Q)
        hsp hsp_bnd (by omega) hrho hrowBase hspD hx8D hx19D hx20D hx21D hx22D hx23D hx24D hx25D hx26D hx27D hx28D hx29D hc0 hc1 hc2
        (fun _ _ _ _ rbNext _ _ _ _ _ _ => Reaches.mono_pre (by drop_frame) (hcont rbNext))
        (fun h2 => absurd h2 (by omega)))
  refine Reaches.mono_pre (by sep_perm)
    (step_sample_sponge6 (Q := ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ (ptsToUninit rowBase 0x600 ∗ Q))
      hpl rbP hsp hsp_bnd (by omega) hrho fun rbEnd =>
      step_sample_init (Q := ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ (ptsToUninit rowBase 0x600 ∗ Q))
        rbEnd hsp hsp_bnd (by omega)
        (fun rbD hws0 hws1 hws2 hsp' hx8 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hc0 hc1 hc2 =>
          Reaches.mono_pre (by sep_perm)
            (hdone rbD 0 hws0 hws1 hws2 hsp' hx8 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hc0 hc1 hc2))
        fun rbRef c0 c1 c2 hws0 hws1 hws2 hlt hcl0 hcl1 hcl2 =>
          Reaches.mono_pre (by dsimp only [DecapsRefillPre, keccakPermuteN]; sep_perm)
            (decaps_refill_fuel_row (maxWit + 1) maxWit rbRef (extra := 0) hsp hw0 hw1 hw2 (by omega) hlt hcl0 hcl1 hcl2 hdone))

attribute [local irreducible] dualLane keccakF1600 sAbs in
private theorem step_decaps_div_row_enter {pl : LinkPlacement} (hpl : Decaps768Placement pl)
    (rbP : MachineRegs) {sp : BitVec 64} {r : Nat} {rho : List (BitVec 8)} {Q : SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hr : r < 3) (hrho : rho.length = 32) (hdiv : ¬ RowTerm3 rho r) :
    Reaches (fun _ => False) (pl.atomAddr decapsulateNeonAtom.id + 0x42f4#64)
      (Decaps768LoadedCtx pl ∗ regsOwn (decapsOuterRegs rbP pl sp (BitVec.ofNat 64 r)) ∗
        decapsSampleConstSlots sp rho ∗ ptsToUninit (sp + 0x260#64) 0x6f0 ∗ ptsToUninit (sp + 0x16b0#64) 0x660 ∗
        ptsToUninit (sp + 0x4b60#64) 0x18 ∗ ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ Q)
      (fun pc => ⌜pc = pl.atomAddr decapsulateNeonAtom.id + 0x6380#64⌝ ∗ DecapsLoopInv pl sp rho emp r 0) := by
  refine Reaches.mono_pre (by drop_frame)
    (step_sample_sponge6 (Q := ptsToUninit (sp + 0x5160#64) 0x1f8) hpl rbP hsp hsp_bnd hr hrho fun rbEnd =>
      step_sample_init (Q := ptsToUninit (sp + 0x5160#64) 0x1f8) rbEnd hsp hsp_bnd hr
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc0 hc1 hc2 => False.elim (false_of_not_rowTerm3_clamped256 hdiv hc0 hc1 hc2))
        fun rbRef c0 c1 c2 hws0 hws1 hws2 _ hcl0 hcl1 hcl2 =>
          Reaches.mono_pre (by dsimp only [DecapsRefillPre, keccakPermuteN]; drop_frame)
            (pack_decapsLoopInv (rbRef := rbRef) (Q := emp) hcl0 hcl1 hcl2))

set_option maxHeartbeats 800000 in
attribute [local irreducible] poly16ToBytes in
private theorem step_decaps_to_42f4 {pl : LinkPlacement} (hpl : Decaps768Placement pl)
    {rb0 : MachineRegs} {stackNeed : Nat} {dqDk dqCt1 dqCt2 : Dfrac}
    {dkVec : List.Vector (BitVec 8) 2400} {ct1Bs ct2Bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hstack : 27088 ≤ stackNeed)
    (hct1 : ct1Bs.length = 960) (hct2 : ct2Bs.length = 128)
    (hcont : ∀ rbP : MachineRegs,
      let sp := rb0.sp - 25952#64
      let rho := (dkVec.toList.drop 2304).take 32
      sp.toNat % 16 = 0 → sp.toNat + 0x6560 ≤ 2 ^ 64 →
      Reaches (fun _ => False) (pl.atomAddr decapsulateNeonAtom.id + 0x42f4#64)
        (Decaps768LoadedCtx pl ∗ regsOwn (decapsOuterRegs rbP pl sp 0#64) ∗
          decapsSampleConstSlots sp rho ∗ ptsToUninit (sp + 0x260#64) 0x6f0 ∗ ptsToUninit (sp + 0x16b0#64) 0x660 ∗
          ptsToUninit (sp + 0x4b60#64) 0x18 ∗ ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ ptsToUninit (sp + 0x5800#64) 0x5e8 ∗
          ptsToUninit (sp + 0x34d0#64) 0x600 ∗ ptsToUninit (sp + 0x3ad0#64) 0x600) post) :
    Reaches (fun _ => False) (pl.symAddr mlkemDecapsSym)
      (Decaps768LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗
        ptsTo rb0.x0 dqDk dkVec.toList ∗ ptsTo rb0.x1 dqCt1 ct1Bs ∗ ptsTo rb0.x2 dqCt2 ct2Bs) post := by
  change Reaches _ (pl.symAddr Decaps768Defs.mlkemDecapsSym) _ _
  rw [hpl.sym_decaps]
  have hdk_len : dkVec.toList.length = 2400 := dkVec.toList_length
  have hne_dk : dkVec.toList ≠ [] := by intro h; simp [h] at hdk_len
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ptsTo rb0.x0 dqDk dkVec.toList ∗
    (Decaps768LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗ ptsTo rb0.x1 dqCt1 ct1Bs ∗ ptsTo rb0.x2 dqCt2 ct2Bs)) ?_
  refine Reaches_ptsTo_va_bound hne_dk fun hdk_va => ?_
  have hdk_bnd : rb0.x0.toNat + 2400 ≤ 2 ^ 64 := Nat.le_trans (hdk_len ▸ hdk_va) (by decide)
  have hcode_w : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded decapsulateWrapperAtom pl := by
    dsimp only [Decaps768LoadedCtx]; sep_cancel
  have hdup_w :
      (ptsTo rb0.x0 dqDk dkVec.toList ∗ (Decaps768LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗ ptsTo rb0.x1 dqCt1 ct1Bs ∗ ptsTo rb0.x2 dqCt2 ct2Bs)) ⊢
      (CodeAtomLoaded decapsulateWrapperAtom pl ∗ Decaps768LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗
        ptsTo rb0.x0 dqDk dkVec.toList ∗ ptsTo rb0.x1 dqCt1 ct1Bs ∗ ptsTo rb0.x2 dqCt2 ct2Bs) := by
    refine Entails.trans (by sep_perm : _ ⊢ Decaps768LoadedCtx pl ∗
      (regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗ ptsTo rb0.x0 dqDk dkVec.toList ∗ ptsTo rb0.x1 dqCt1 ct1Bs ∗ ptsTo rb0.x2 dqCt2 ct2Bs)) ?_
    conv_lhs => rw [pers_dup (Decaps768LoadedCtx pl)]
    rw [sepConj_assoc]
    exact sepConj_mono_left _ hcode_w
  refine Reaches.mono_pre hdup_w ?_
  sym_steps 4
  refine Reaches.mono_pre (by drop_frame : _ ⊢ Decaps768LoadedCtx pl ∗ regsOwn _ ∗
    (StackBelow rb0.sp stackNeed ∗ ptsTo rb0.x0 dqDk dkVec.toList ∗ ptsTo rb0.x1 dqCt1 ct1Bs ∗ ptsTo rb0.x2 dqCt2 ct2Bs)) ?_
  refine step_atom_jump26_enter hcode_w
    (r := { offset := 0x10, kind := .jump26, target := .atom decapsulateNeonAtom.id 0, addend := 0 })
    (by decide) rfl rfl rfl hpl.ven_wrapper (by decide) (by decide) ?_
  simp only [LinkPlacement.targetBase, BitVec.add_zero]
  let rbW : MachineRegs := { rb0 with x0 := rb0.x8, x1 := rb0.x0, x2 := rb0.x1, x3 := rb0.x2 }
  refine reaches_frame
    (step_decaps_decode hpl rbW (sretPtr := rb0.x8) (dkPtr := rb0.x0) (ct1Ptr := rb0.x1) (ct2Ptr := rb0.x2)
      (cap := stackNeed) (dqDk := dqDk) (dqCt1 := dqCt1) (dqCt2 := dqCt2)
      hsp0 (by omega) hdk_len hct1 hct2 rfl rfl rfl rfl
      fun sp s0 s1 s2 u0 u1 u2 vPoly rb1 hsp_sub _ hsp_al hsp_hi
        hs0_b hs0_r hs1_b hs1_r hs2_b hs2_r hu0_b hu0_r hu1_b hu1_r hu2_b hu2_r hv_b hv_r
        r1_sp r1_22 r1_25 r1_28 r1_29 => ?_)
    (by sep_cancel; exact Entails.rfl)
  dsimp only [rbW] at hsp_sub
  subst hsp_sub
  dsimp only [DecapsDecodeSpills, DecapsDecodeUninit]
  refine reaches_frame
    (step_cpaDec hpl (keccak_neon_holds hpl.toKeccakNeonPlacement) rb1 (sp := rb0.sp - 25952#64) (dkPtr := rb0.x0)
      (cap := stackNeed - 25952) (dqDk := dqDk) s0 s1 s2 u0 u1 u2 vPoly
      (by omega) hdk_len hct1 hct2 hsp_al hsp_hi r1_sp r1_29
      hs0_b hs0_r hs1_b hs1_r hs2_b hs2_r hu0_b hu0_r hu1_b hu1_r hu2_b hu2_r hv_b hv_r
      fun _ _ _ rb2 _ _ _ _ _ _ _ r2_sp r2_22 r2_24 r2_25 _ _ r2_28 r2_29 => ?_)
    (by sep_cancel; exact Entails.rfl)
  let sp := rb0.sp - 25952#64
  have hm260_pre : (ptsToUninit (sp + 0x260#64) 0x590 ∗ ptsToUninit (sp + 0x7f0#64) 0x30) = ptsToUninit (sp + 0x260#64) 0x5c0 := by
    rw [decaps_uninit_eq_sizes sp 0x260 0x5c0 [0x590, 0x30] rfl]; dsimp only [decapsUninitSizes, Nat.reduceAdd]
  have hp16b0 : ptsToUninit (sp + 0x16b0#64) 0x1820 = (ptsToUninit (sp + 0x16b0#64) 0x660 ∗ ptsToUninit (sp + 0x1d10#64) 0x11c0) :=
    uninit_split_at sp 0x16b0 0x660 0x11c0 (by decide)
  have hp34d0 : ptsToUninit (sp + 0x34d0#64) 0x1200 =
      (ptsToUninit (sp + 0x34d0#64) 0x600 ∗ ptsToUninit (sp + 0x3ad0#64) 0x600 ∗ ptsToUninit (sp + 0x40d0#64) 0x600) := by
    rw [uninit_split_at sp 0x34d0 0x600 0xc00 (by decide), uninit_split_at sp 0x3ad0 0x600 0x600 (by decide)]
  have hp46f0 : ptsToUninit (sp + 0x46f0#64) 0x1710 =
      (ptsToUninit (sp + 0x46f0#64) 0x470 ∗ ptsToUninit (sp + 0x4b60#64) 0x18 ∗ ptsToUninit (sp + 0x4b78#64) 0x5e8 ∗
       ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ ptsToUninit (sp + 0x5358#64) 0x4a8 ∗ ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ ptsToUninit (sp + 0x5de8#64) 0x18) := by
    rw [uninit_split_at sp 0x46f0 0x470 0x12a0 (by decide), uninit_split_at sp 0x4b60 0x18 0x1288 (by decide),
        uninit_split_at sp 0x4b78 0x5e8 0xca0 (by decide), uninit_split_at sp 0x5160 0x1f8 0xaa8 (by decide),
        uninit_split_at sp 0x5358 0x4a8 0x600 (by decide), uninit_split_at sp 0x5800 0x5e8 0x18 (by decide)]
  exact reaches_frame
    (step_sample_setup (dqDk := dqDk) (dkBs := dkVec.toList) (rho := (dkVec.toList.drop 2304).take 32)
      (Q := ptsToUninit (sp + 0x16b0#64) 0x660 ∗ ptsToUninit (sp + 0x4b60#64) 0x18 ∗
        ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ ptsToUninit (sp + 0x5800#64) 0x5e8 ∗
        ptsToUninit (sp + 0x34d0#64) 0x600 ∗ ptsToUninit (sp + 0x3ad0#64) 0x600)
      hpl hdk_len hdk_bnd rfl hsp_al hsp_hi r2_sp (r2_22.trans r1_22) r2_24 (r2_25.trans r1_25) (r2_28.trans r1_28) r2_29
      fun rbP => Reaches.mono_pre (by drop_frame) (hcont rbP hsp_al hsp_hi))
    (by sep_rw [hm260_pre]; rw [hp16b0, hp34d0, hp46f0]; drop_frame)

private theorem step_decaps_to_hdr {pl : LinkPlacement} (hpl : Decaps768Placement pl)
    {rb0 : MachineRegs} {stackNeed : Nat} {dqDk dqCt1 dqCt2 : Dfrac}
    {dkVec : List.Vector (BitVec 8) 2400} {ct1Bs ct2Bs : List (BitVec 8)}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hstack : 27088 ≤ stackNeed)
    (hct1 : ct1Bs.length = 960) (hct2 : ct2Bs.length = 128) (hdiv : ¬ Mlkem768DecapsTerminates dkVec) :
    let rho := (dkVec.toList.drop 2304).take 32
    ∃ (sp : BitVec 64) (r : Nat), sp.toNat % 16 = 0 ∧ ¬ RowTerm3 rho r ∧
      Reaches (fun _ => False) (pl.symAddr mlkemDecapsSym)
        (Decaps768LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗
          ptsTo rb0.x0 dqDk dkVec.toList ∗ ptsTo rb0.x1 dqCt1 ct1Bs ∗ ptsTo rb0.x2 dqCt2 ct2Bs)
        (fun pc => ⌜pc = pl.atomAddr decapsulateNeonAtom.id + 0x6380#64⌝ ∗ DecapsLoopInv pl sp rho emp r 0) := by
  let rho := (dkVec.toList.drop 2304).take 32
  have hrho : rho.length = 32 := by
    dsimp only [rho]; rw [List.length_take, List.length_drop, dkVec.toList_length]; decide
  have hmat_div : ¬ Shake128MatrixTerminates rho 3 := hdiv
  let sp := rb0.sp - 25952#64
  rcases exists_first_div_idx3 hrho hmat_div with hr0 | ⟨ht0, hr1⟩ | ⟨ht0, ht1, hr2⟩
  · refine ⟨sp, 0, ?_, hr0, step_decaps_to_42f4 hpl hsp0 hstack hct1 hct2 fun rbP h16 hbnd =>
      step_decaps_div_row_enter hpl rbP h16 hbnd (by decide) hrho hr0⟩
    exact SampleNttDivInc768Aux.bv64_sub_mod16 hsp0
  · refine ⟨sp, 1, SampleNttDivInc768Aux.bv64_sub_mod16 hsp0, hr1, step_decaps_to_42f4 hpl hsp0 hstack hct1 hct2 fun rbP h16 hbnd => ?_⟩
    exact reaches_of_entails
      (step_decaps_term_row_lt2 (r := 0) (rowBase := sp + 0x34d0#64) (Q := emp) hpl rbP h16 hbnd (by decide) hrho ht0 rfl fun rb1 =>
        step_decaps_div_row_enter hpl rb1 h16 hbnd (by decide) hrho hr1 (Q := emp)) (by drop_frame)
  · refine ⟨sp, 2, SampleNttDivInc768Aux.bv64_sub_mod16 hsp0, hr2, step_decaps_to_42f4 hpl hsp0 hstack hct1 hct2 fun rbP h16 hbnd => ?_⟩
    exact reaches_of_entails
      (step_decaps_term_row_lt2 (r := 0) (rowBase := sp + 0x34d0#64) (Q := ptsToUninit (sp + 0x3ad0#64) 0x600)
        hpl rbP h16 hbnd (by decide) hrho ht0 rfl fun rb1 => reaches_of_entails
          (step_decaps_term_row_lt2 (r := 1) (rowBase := sp + 0x3ad0#64) (Q := emp) hpl rb1 h16 hbnd (by decide) hrho ht1 rfl fun rb2 =>
            step_decaps_div_row_enter hpl rb2 h16 hbnd (by decide) hrho hr2 (Q := emp)) (by drop_frame)) (by drop_frame)

theorem step_decaps_diverge_execAt_of_onStop {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pl : LinkPlacement} (hpl : Decaps768Placement pl) {rb : MachineRegs} {stackNeed : Nat}
    {dqDk dqCt1 dqCt2 : Dfrac} {dkVec : List.Vector (BitVec 8) 2400} {ct1Bs ct2Bs : List (BitVec 8)}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 27088 ≤ stackNeed)
    (hct1 : ct1Bs.length = 960) (hct2 : ct2Bs.length = 128) (hdiv : ¬ Mlkem768DecapsTerminates dkVec)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pl.symAddr mlkemDecapsSym → MachineRegs.ofState u = rb →
      u.mem.readBytes rb.x0 2400 = dkVec.toList → (∀ sf, Steps Program.pureMem u sf → sf.status = .Running) → onStop u) :
    (stopAllowed onStop ∗
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsTo rb.x0 dqDk dkVec.toList ∗ ptsTo rb.x1 dqCt1 ct1Bs ∗ ptsTo rb.x2 dqCt2 ct2Bs)) ⊢
      ExecAt onExit (pl.symAddr mlkemDecapsSym) := by
  obtain ⟨sp, row, hsp16, hrow_div, hEntry⟩ := step_decaps_to_hdr hpl hsp hstack hct1 hct2 hdiv
  let pc_hdr := pl.atomAddr decapsulateNeonAtom.id + 0x6380#64
  let pc_mid := pl.atomAddr decapsulateNeonAtom.id + 0x63e0#64
  let rho := (dkVec.toList.drop 2304).take 32
  exact stop_diverge_loop (pc_hdr := pc_hdr) (pc_mid := fun _ => pc_mid)
    (Inv := fun r => DecapsLoopInv pl sp rho emp row r)
    (Mid := fun r => IncLoopMid pc_mid pc_hdr (DecapsLoopInv pl sp rho emp row (r + 1)))
    (rb := rb) (ptr := rb.x0) (dq := dqDk) (bs := dkVec.toList)
    (by sep_frame) hEntry (fun r => decaps_loop_mid hsp16 hrow_div r) (fun _ => reaches_back_incLoopMid)
    (fun _ => bv_add_ne_of_ne _ 0x63e0#64 0x6380#64 (by decide))
    (fun u hrun hpc hrb hbs hdiv_u => hstop u hrun hpc hrb (by rwa [dkVec.toList_length] at hbs) hdiv_u)

end LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768Decaps
