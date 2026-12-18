/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncapsa -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecapsa -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccakEnc
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccakDec
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps2
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps2
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps2a
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a

/-!
# Kyber-1024 `SampleNTT` Per-Row Non-Termination & Loop Oscillation (`SampleNttDivKyberAux`)

Proves the pure 4-row termination dichotomy (`RowTerminates`, `exists_first_div_row`,
`rowClampedInv_not_all256`), per-row terminating and loop-entering steppers (`enc_row_term_ok`,
`enc_row_enter_hdr`, `dec_row_term_ok`, `dec_row_enter_hdr`), and the infinite extra-block
`SHAKE-128` loop transitions (`+0x29bc ↔ +0x2a08` in `kyberEncapsNeonAtom` and
`+0x632c ↔ +0x6378` in `kyberDecapsNeonAtom`) when `¬ RowTerminates rho i` for
[LibsignalBinary](../../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyberAux

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails MachineRegs Reaches emp regsOwn ptsTo ptsToUninit
  pure_sepConj_intro_left sepExists_intro)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.MLKEM (Shake128SeedTerminates Shake128MatrixTerminates)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (KeccakState keccakF1600 keccakAbsorb
  keccakPermuteN shake128BlockAt parseRej12Candidates shake128FirstBlocks)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (shake128BlockAt_length
  parseRej12Candidates_shake128FirstBlocks_succ parseRej12Candidates_shake128_mono)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom lane64_dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (kyberEncapsNeonAtom kyberDecapsNeonAtom lane64_simdZip1_2d lane64_simdZip2_2d)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (cnts4 slots4)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej4 (rejWrap_enc2_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej (rejWrap_dec2_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp (rejClampEnc2Atom_sub clamp2ReadEnc
  clamp2WriteUninitEnc clamp2WrittenEnc rejClampEnc2_ok rejClampDec2Atom_sub clamp2ReadDec
  clamp2WriteUninitDec clamp2WrittenDec rejClampDec2_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 (sp_off_no_wrap ptsToUninit_eq_uninit8Range rate21LanesAt fold_rate21LanesAt)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (rej_extra1_clamped RowClampedInv row_extra_lt_budget enter_seg_block step_keccak_block exit_keccak_block)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak (shake128Seed shake128BlockAt_of_permute_succ)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccakEnc (encK6Atom_sub encK6ExitMem encK6_ok encK7Atom_sub encK7ExitMem encK7_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccakDec (decK6Atom_sub decK6ExitMem decK6_ok decK7Atom_sub decK7ExitMem decK7_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0a (KyberSampleEncapsPlacement EncapsSampleCtx EncRowRegs encRowConsts encRowScratchUninit)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0b (spDual spU16)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0 (enc_absorb6_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps1 (encExtraHdrSpills enc_init3_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps2a (EncPostSqueezeRegsLocal
  encExtraHdrVStateLocal encExtraLoopSpills ps_of_k6Keep ps_of_k7Keep ps_of_wrapKeep ps_of_clampKeep
  encPreK6Atom encPreK6Atom_len encPreK6Atom_norel encPreK6Atom_align encPreK6Atom_sub
  encK6ToK7Atom encK6ToK7Atom_len encK6ToK7Atom_norel encK6ToK7Atom_align encK6ToK7Atom_sub
  encExtraSqzAtom encExtraSqzAtom_len encExtraSqzAtom_norel encExtraSqzAtom_align encExtraSqzAtom_sub
  rejWrapEnc2Atom_sub enter_sub3_block exit_wrap2_block exit_clamp2_more cnts4_60c0_eq slots4_0a30_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps2 (enc_extra_iter_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncapsa (EncSamplePolyOk enc_row_copy_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps0a (KyberSampleDecapsPlacement DecapsSampleCtx DecRowRegs decRowConsts decRowScratchUninit)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps0 (dec_absorb6_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a (DecPostSqueezeRegs enter_wrap_block exit_wrap_block decExtraHdrVState decExtraHdrSpills)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1 (dec_init3_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps2a (
  decExtraPreK6Atom decExtraPreK6Atom_len decExtraPreK6Atom_norel decExtraPreK6Atom_align decExtraPreK6Atom_sub
  decExtraK6ToK7Atom decExtraK6ToK7Atom_len decExtraK6ToK7Atom_norel decExtraK6ToK7Atom_align decExtraK6ToK7Atom_sub
  decExtraSqueeze1Atom decExtraSqueeze1Atom_len decExtraSqueeze1Atom_norel decExtraSqueeze1Atom_align decExtraSqueeze1Atom_sub
  rejWrapDec2Atom_sub enter_clamp2_block exit_clamp2_more_block cnts4_6750_eq slots4_10c0_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps2 (dec_extra_step_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecapsa (DecSamplePolyOk dec_row_copy_ok)

/-! ## 1. Pure 4-Row Non-Termination Dichotomy & `LoopMid` Combinators -/

@[expose] def RowTerminates (rho : List (BitVec 8)) (i : Nat) : Prop :=
  ∀ j : Nat, j < 4 → Shake128SeedTerminates (rho.take 32 ++ [BitVec.ofNat 8 i, BitVec.ofNat 8 j])

theorem exists_first_div_row {rho : List (BitVec 8)} (hdiv : ¬ Shake128MatrixTerminates rho 4) :
    ∃ i₀ : Nat, i₀ < 4 ∧ (∀ r : Nat, r < i₀ → RowTerminates rho r) ∧ ¬ RowTerminates rho i₀ := by
  by_cases h0 : RowTerminates rho 0
  · by_cases h1 : RowTerminates rho 1
    · by_cases h2 : RowTerminates rho 2
      · by_cases h3 : RowTerminates rho 3
        · exfalso; apply hdiv; intro i j hi hj
          exact match i, (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with
          | _, .inl rfl => h0 j hj | _, .inr (.inl rfl) => h1 j hj
          | _, .inr (.inr (.inl rfl)) => h2 j hj | _, .inr (.inr (.inr rfl)) => h3 j hj
        · exact ⟨3, by decide, fun r hr => match r, (by omega : r = 0 ∨ r = 1 ∨ r = 2) with
            | _, .inl rfl => h0 | _, .inr (.inl rfl) => h1 | _, .inr (.inr rfl) => h2, h3⟩
      · exact ⟨2, by decide, fun r hr => match r, (by omega : r = 0 ∨ r = 1) with
          | _, .inl rfl => h0 | _, .inr rfl => h1, h2⟩
    · exact ⟨1, by decide, fun r hr => (by omega : r = 0) ▸ h0, h1⟩
  · exact ⟨0, by decide, fun _ hr => absurd hr (by omega), h0⟩

theorem row_budget_of_rowTerminates {rho : List (BitVec 8)} {i : Nat}
    (hrow : RowTerminates rho i) (hrho : rho.length = 32) :
    ∃ W : Nat, ∀ j < 4, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho i j) (W + 3))).length := by
  have hs : ∀ j < 4, Shake128SeedTerminates (shake128Seed rho i j) := fun j hj => by
    have h := hrow j hj; rwa [List.take_of_length_le (by omega)] at h
  obtain ⟨e0, he0⟩ := hs 0 (by decide); obtain ⟨e1, he1⟩ := hs 1 (by decide)
  obtain ⟨e2, he2⟩ := hs 2 (by decide); obtain ⟨e3, he3⟩ := hs 3 (by decide)
  refine ⟨max (max e0 e1) (max e2 e3), fun j hj => ?_⟩
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · exact Nat.le_trans he0 (parseRej12Candidates_shake128_mono (by omega))
  · exact Nat.le_trans he1 (parseRej12Candidates_shake128_mono (by omega))
  · exact Nat.le_trans he2 (parseRej12Candidates_shake128_mono (by omega))
  · exact Nat.le_trans he3 (parseRej12Candidates_shake128_mono (by omega))

theorem rowClampedInv_not_all256 {rho : List (BitVec 8)} {i extra : Nat} {h0 h1 h2 h3 : List (BitVec 16)}
    (hdiv : ¬ RowTerminates rho i) (hrho : rho.length = 32) (hinv : RowClampedInv rho i extra 256 256 256 256 h0 h1 h2 h3) : False := by
  apply hdiv; intro j hj; rw [List.take_of_length_le (by omega : rho.length ≤ 32)]; rcases hinv with ⟨hi0, hi1, hi2, hi3⟩
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · exact ⟨extra, (hi0.eq256_iff).mp rfl⟩
  · exact ⟨extra, (hi1.eq256_iff).mp rfl⟩
  · exact ⟨extra, (hi2.eq256_iff).mp rfl⟩
  · exact ⟨extra, (hi3.eq256_iff).mp rfl⟩

@[expose] def LoopMid (pc_mid pc_hdr : BitVec 64) (InvNext : SepProp) : SepProp :=
  ∃ₛ P_mid : SepProp, ⌜Reaches (fun _ => False) pc_mid P_mid (fun pc => ⌜pc = pc_hdr⌝ ∗ InvNext)⌝ ∗ P_mid
theorem reaches_cut_loopMid {pc_mid pc_hdr : BitVec 64} {P_mid InvNext : SepProp}
    (hrest : Reaches (fun _ => False) pc_mid P_mid (fun pc => ⌜pc = pc_hdr⌝ ∗ InvNext)) :
    Reaches (fun _ => False) pc_mid P_mid (fun pc => ⌜pc = pc_mid⌝ ∗ LoopMid pc_mid pc_hdr InvNext) := by
  refine Reaches.mono_pre (pure_sepConj_intro_left rfl ?_)
    (Reaches.refl_post (fun _ => False) pc_mid (fun pc => ⌜pc = pc_mid⌝ ∗ LoopMid pc_mid pc_hdr InvNext))
  unfold LoopMid; exact Entails.trans (pure_sepConj_intro_left hrest Entails.rfl)
    (sepExists_intro (fun Q => ⌜Reaches (fun _ => False) pc_mid Q (fun pc => ⌜pc = pc_hdr⌝ ∗ InvNext)⌝ ∗ Q) P_mid)
theorem reaches_back_loopMid {pc_mid pc_hdr : BitVec 64} {InvNext : SepProp} :
    Reaches (fun _ => False) pc_mid (LoopMid pc_mid pc_hdr InvNext) (fun pc => ⌜pc = pc_hdr⌝ ∗ InvNext) :=
  Reaches.exists_left fun _ => Reaches.pure_left fun h => h

/-! ## 2. Encaps Row Steppers & Non-Terminating Loop (`+0x29bc ↔ +0x2a08`) -/

@[expose] def rowPerm (rho : List (BitVec 8)) (i r j : Nat) : KeccakState :=
  keccakPermuteN (r + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho i j))

@[expose] def EncLoopInv (pl : LinkPlacement) (ctx : SepProp) (sp fp : BitVec 64)
    (rho : List (BitVec 8)) (i r : Nat) : SepProp :=
  ∃ₛ (rb : MachineRegs) (d0 d1 d2 d3 : Nat) (h0 h1 h2 h3 : List (BitVec 16)),
    ⌜sp.toNat % 16 = 0 ∧ sp.toNat + 0x8000 ≤ 2 ^ 64 ∧ EncPostSqueezeRegsLocal pl sp fp i rb ∧
      encExtraHdrVStateLocal rb (rowPerm rho i r 0) (rowPerm rho i r 1) (rowPerm rho i r 2) (rowPerm rho i r 3) ∧
      RowClampedInv rho i r d0 d1 d2 d3 h0 h1 h2 h3⌝ ∗
    (ctx ∗ (regsOwn rb ∗
      (encExtraLoopSpills sp (rowPerm rho i r 0) (rowPerm rho i r 1) (rowPerm rho i r 2) (rowPerm rho i r 3) ∗
      cnts4 (sp + 0x60c0#64) d0 d1 d2 d3 ∗ slots4 (sp + 0x0a30#64) h0 h1 h2 h3 ∗
      ptsToUninit (sp + 0x68c0#64) 672 ∗ emp)))

theorem encLoopInv_intro {pl : LinkPlacement} {ctx P : SepProp} {sp fp : BitVec 64}
    {rho : List (BitVec 8)} {i r d0 d1 d2 d3 : Nat} {h0 h1 h2 h3 : List (BitVec 16)} {rb : MachineRegs}
    (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    (hps : EncPostSqueezeRegsLocal pl sp fp i rb)
    (hv : encExtraHdrVStateLocal rb (rowPerm rho i r 0) (rowPerm rho i r 1) (rowPerm rho i r 2) (rowPerm rho i r 3))
    (hinv : RowClampedInv rho i r d0 d1 d2 d3 h0 h1 h2 h3)
    (hmem : P ⊢ ctx ∗ (regsOwn rb ∗
      (encExtraLoopSpills sp (rowPerm rho i r 0) (rowPerm rho i r 1) (rowPerm rho i r 2) (rowPerm rho i r 3) ∗
      cnts4 (sp + 0x60c0#64) d0 d1 d2 d3 ∗ slots4 (sp + 0x0a30#64) h0 h1 h2 h3 ∗
      ptsToUninit (sp + 0x68c0#64) 672 ∗ emp))) :
    P ⊢ EncLoopInv pl ctx sp fp rho i r := by
  unfold EncLoopInv
  refine Entails.trans ?_ (sepExists_intro _ rb); refine Entails.trans ?_ (sepExists_intro _ d0)
  refine Entails.trans ?_ (sepExists_intro _ d1); refine Entails.trans ?_ (sepExists_intro _ d2)
  refine Entails.trans ?_ (sepExists_intro _ d3); refine Entails.trans ?_ (sepExists_intro _ h0)
  refine Entails.trans ?_ (sepExists_intro _ h1); refine Entails.trans ?_ (sepExists_intro _ h2)
  refine Entails.trans ?_ (sepExists_intro _ h3)
  exact pure_sepConj_intro_left ⟨hsp16, hspBnd, hps, hv, hinv⟩ hmem

private theorem bupd_uninit16_cons {a : BitVec 64} {v : BitVec 128} {P Q : SepProp}
    (h : P ⊢ AtomSep.bupd Q) :
    (ptsTo a .full (Arm64.leBytes128 v) ∗ P) ⊢ AtomSep.bupd (ptsToUninit a 16 ∗ Q) := by
  have h1 : ptsTo a .full (Arm64.leBytes128 v) ⊢ AtomSep.bupd (ptsToUninit a 16) := by
    refine Entails.trans (AtomSep.ptsTo_uninit_of_full _ _) ?_
    rw [show (Arm64.leBytes128 v).length = 16 from rfl]; exact Entails.rfl
  sep_rw [h1, h]; rw [AtomSep.sepConj_comm]; exact AtomSep.bupd_intro _

private theorem bupd_uninit16_list :
    ∀ (xs : List (BitVec 64 × BitVec 128)) (R : SepProp),
      (xs.foldr (fun p acc => ptsTo p.1 .full (Arm64.leBytes128 p.2) ∗ acc) R) ⊢
      AtomSep.bupd (xs.foldr (fun p acc => ptsToUninit p.1 16 ∗ acc) R)
  | [], R => AtomSep.bupd_intro R
  | (_, _) :: rest, R => bupd_uninit16_cons (bupd_uninit16_list rest R)

private theorem aux_fast_word32_eq {xs : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off xs) = w) :
    AsmCore.word32OfBytesLE xs off = w := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]; exact h

private theorem aux_fast_len_eq {xs : List (BitVec 8)} {n : Nat}
    (h : AtomSep.Process.fastLenBytes xs = n) :
    xs.length = n := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; exact h

private theorem reaches_bupd_tail {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx reg r1 r2 : SepProp} {post : BitVec 64 → SepProp}
    (h : r1 ⊢ AtomSep.bupd r2)
    (hcont : Reaches onExit pc (ctx ∗ (reg ∗ r2)) post) :
    Reaches onExit pc (ctx ∗ (reg ∗ r1)) post :=
  Reaches.bupd_left
    (Entails.trans
      (AtomSep.sepConj_mono_right ctx
        (Entails.trans (AtomSep.sepConj_mono_right reg h) (AtomSep.bupd_frame_l reg r2)))
      (AtomSep.bupd_frame_l ctx (reg ∗ r2)))
    hcont

section FastSpTree
open Lean Meta Elab Tactic

private meta def extractAtomOff? (baseExpr atom : Expr) : Option Nat :=
  let hc := atom.cleanupAnnotations
  let baseC := baseExpr.cleanupAnnotations
  let getOff? (sa0 : Expr) : Option Nat :=
    let sa := sa0.cleanupAnnotations
    if sa == baseC then some 0
    else if sa.isAppOfArity ``HAdd.hAdd 6 && (sa.getArg! 4).cleanupAnnotations == baseC then
      match LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0.evalGroundBvAny? (sa.getArg! 5) with
      | some (64, off) => some off
      | _ => none
    else none
  if hc.isAppOfArity ``AtomSep.ptsTo 3 then getOff? (hc.getArg! 0)
  else if hc.isAppOfArity ``AtomSep.ptsToUninit 2 then getOff? (hc.getArg! 0)
  else none

private meta def normSpAtom (baseExpr : Expr) (offNat : Nat) (atom : Expr) : MetaM Expr := do
  let hc := atom.cleanupAnnotations
  let normAddr (sa0 : Expr) : Expr :=
    let sa := sa0.cleanupAnnotations
    if offNat == 0 && sa == baseExpr.cleanupAnnotations then baseExpr
    else if sa.isAppOfArity ``HAdd.hAdd 6 then
      mkApp2 sa.appFn!.appFn! baseExpr (AtomSep.SymExecImpl.mkBv64OfNat offNat)
    else sa0
  if hc.isAppOfArity ``AtomSep.ptsTo 3 then
    return mkApp3 (mkConst ``AtomSep.ptsTo) (normAddr (hc.getArg! 0)) (hc.getArg! 1) (hc.getArg! 2)
  else if hc.isAppOfArity ``AtomSep.ptsToUninit 2 then
    let szRaw := hc.getArg! 1
    let szNorm ←
      if let some szNat := LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0.evalGroundNatLit? szRaw then
        mkAppOptM ``OfNat.ofNat #[mkConst ``Nat, mkNatLit szNat, none]
      else pure szRaw
    return mkApp2 (mkConst ``AtomSep.ptsToUninit) (normAddr (hc.getArg! 0)) szNorm
  else return atom

private meta def mkSepChain (xs : Array Expr) : Expr :=
  if xs.isEmpty then mkConst ``AtomSep.emp
  else Id.run do
    let mut acc := xs[xs.size - 1]!
    for i in [1 : xs.size] do
      acc := mkApp2 (mkConst ``AtomSep.sepConj) xs[xs.size - 1 - i]! acc
    return acc

private meta def evalAuxNat? (e : Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  match ec with
  | .lit (.natVal n) => some n
  | _ =>
    if ec.isAppOfArity ``OfNat.ofNat 3 then
      match (ec.getArg! 1).cleanupAnnotations with
      | .lit (.natVal n) => some n
      | _ => none
    else none

private meta def evalAuxBv32? (e : Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``BitVec.ofNat 2 then
    if evalAuxNat? (ec.getArg! 0) == some 32 then evalAuxNat? (ec.getArg! 1) else none
  else if ec.isAppOfArity ``OfNat.ofNat 3 then evalAuxNat? (ec.getArg! 1)
  else none

private meta partial def rewriteAuxStepProof (e : Expr) :
    MonadCacheT ExprStructEq Expr MetaM Expr :=
  checkCache (⟨e⟩ : ExprStructEq) fun _ => do
    if e.isAppOfArity ``of_decide_eq_true 3 then
      let p := (e.getArg! 0).cleanupAnnotations
      if p.isAppOfArity ``LE.le 4 && (p.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
        let a := p.getArg! 2; let b := p.getArg! 3
        if !a.hasLooseBVars && !b.hasLooseBVars then
          return mkApp3 (mkConst ``Nat.le_of_ble_eq_true) a b
            (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
    if e.isAppOfArity ``id 2 then
      let ty := (e.getArg! 0).cleanupAnnotations
      if let some (eqTy, lhs, rhs) := ty.eq? then
        let lhsC := lhs.cleanupAnnotations
        if lhsC.isAppOfArity ``Arm64.decode 1 then
          let wArg := lhsC.getArg! 0
          if let some wNat := evalAuxBv32? wArg then
            let rhsC := rhs.cleanupAnnotations
            if rhsC.isAppOfArity ``Option.some 2 then
              let instExpr := rhsC.getArg! 1
              let nLit := mkRawNatLit wNat
              let optNat := mkApp (mkConst ``Option [Level.zero]) (mkConst ``Nat)
              let someN := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Nat) nLit
              let encCall := mkApp (mkConst ``AtomSep.FastDecode.encodeFastNat) instExpr
              if ← isDefEq encCall someN then
                let hEnc ← mkExpectedTypeHint
                  (mkApp2 (mkConst ``Eq.refl [Level.one]) optNat someN) (← mkEq encCall someN)
                return mkApp3 (mkConst ``AtomSep.FastDecode.decode_of_encodeFastNat) instExpr nLit hEnc
              if let some prf ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.mkFastDecodeProof
                  wNat.toUInt32 wArg instExpr then
                return prf
        else if lhsC.isAppOfArity ``AsmCore.word32OfBytesLE 2 then
          let bsExpr := lhsC.getArg! 0; let offExpr := lhsC.getArg! 1
          if !bsExpr.hasLooseBVars && !bsExpr.hasFVar && !offExpr.hasLooseBVars && !rhs.hasLooseBVars &&
             (evalAuxNat? offExpr).isSome then
            let bv32Ty := mkApp (mkConst ``BitVec) (mkNatLit 32)
            let hFast ← mkExpectedTypeHint
              (mkApp2 (mkConst ``Eq.refl [Level.one]) bv32Ty rhs)
              (← mkEq (mkApp (mkConst ``AtomSep.ObjLink.headWord4)
                (mkApp2 (mkConst ``AtomSep.Process.fastDropBytes) offExpr bsExpr)) rhs)
            return mkAppN (mkConst ``aux_fast_word32_eq) #[bsExpr, offExpr, rhs, hFast]
        else if eqTy.cleanupAnnotations.isConstOf ``Nat && lhsC.isAppOfArity ``List.length 2 then
          let elemTy := (lhsC.getArg! 0).cleanupAnnotations
          let bsExpr := lhsC.getArg! 1
          if elemTy.isAppOfArity ``BitVec 1 && evalAuxNat? (elemTy.getArg! 0) == some 8 &&
             !bsExpr.hasLooseBVars && !bsExpr.hasFVar && !rhs.hasLooseBVars then
            if let some nVal := evalAuxNat? rhs then
              if nVal > 16 then
                let hFast ← mkExpectedTypeHint
                  (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) rhs)
                  (← mkEq (mkApp (mkConst ``AtomSep.Process.fastLenBytes) bsExpr) rhs)
                return mkAppN (mkConst ``aux_fast_len_eq) #[bsExpr, rhs, hFast]
        else if eqTy.cleanupAnnotations.isConstOf ``AtomSep.MachineRegs then
          if !lhs.hasLooseBVars && !rhs.hasLooseBVars then
            if let some prf ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.mkFastWriteRbEq? lhs rhs then
              return prf
    match e with
    | .app f a => return e.updateApp! (← rewriteAuxStepProof f) (← rewriteAuxStepProof a)
    | .lam _ t b _ => return e.updateLambdaE! t (← rewriteAuxStepProof b)
    | .letE _ t v b _ => return e.updateLetE! t (← rewriteAuxStepProof v) (← rewriteAuxStepProof b)
    | .mdata _ b => return e.updateMData! (← rewriteAuxStepProof b)
    | _ => return e

private meta def findLeafIdxAux? (acc : Array Expr) (ec : Expr) : MetaM (Option Nat) := do
  if let some idx := acc.idxOf? ec then return some idx
  for i in [:acc.size] do
    if ec.getAppFn == acc[i]!.getAppFn && (← withReducible (isDefEq ec acc[i]!)) then
      return some i
  return none

private meta partial def collectDistinctLeavesAux (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    let acc1 ← collectDistinctLeavesAux (ec.getArg! 0) acc
    collectDistinctLeavesAux (ec.getArg! 1) acc1
  else if ec.isConstOf ``AtomSep.emp then return acc
  else if (← findLeafIdxAux? acc ec).isSome then return acc
  else return acc.push ec

private meta partial def substLeavesAux (e : Expr) (leaves fvars : Array Expr) : MetaM Expr := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    return mkApp2 (mkConst ``AtomSep.sepConj)
      (← substLeavesAux (ec.getArg! 0) leaves fvars)
      (← substLeavesAux (ec.getArg! 1) leaves fvars)
  else if ec.isConstOf ``AtomSep.emp then return ec
  else match ← findLeafIdxAux? leaves ec with
    | some idx => return fvars[idx]!
    | none => return e

private meta def provePermEqAbstract (lhs rhs : Expr) : MetaM Expr := do
  let leaves1 ← collectDistinctLeavesAux lhs #[]
  let leaves ← collectDistinctLeavesAux rhs leaves1
  let sepTy := mkConst ``AtomSep.SepProp
  let declInfos := (List.range leaves.size).toArray.map fun k =>
    (Name.mkSimple s!"_sp{k}", fun (_ : Array Expr) => Pure.pure sepTy)
  withLocalDeclsD declInfos fun fvars => do
    let lhsAbs ← substLeavesAux lhs leaves fvars
    let rhsAbs ← substLeavesAux rhs leaves fvars
    let some hEqAbs ← AtomSep.SepTacImpl.proveSepPermEq lhsAbs rhsAbs
      | throwError "provePermEqAbstract: proveSepPermEq failed"
    let lam ← mkLambdaFVars fvars hEqAbs
    return mkAppN lam leaves

private meta def fastPullSpCore (mvarId : MVarId) (baseExpr : Expr) (offs : List Nat) (grouped : Bool) :
    MetaM MVarId :=
  mvarId.withContext <| AtomSep.SepTacImpl.withSepRecDepth do
    let (onExit, pc, ctxExpr, regsAtom, rTail, post) ←
      LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge.parseReachesTailGoal mvarId
    let flat ← AtomSep.flattenSepConj rTail
    let atoms := flat.atoms
    let mut byOff : Std.HashMap Nat (Array Nat) := {}
    for i in [:atoms.size] do
      if let some off := extractAtomOff? baseExpr atoms[i]! then
        byOff := byOff.insert off ((byOff.getD off #[]).push i)
    let mut used : Array Bool := Array.replicate atoms.size false
    let mut pulledOrig : Array Expr := #[]
    let mut pulledNorm : Array Expr := #[]
    for off in offs do
      let cands := byOff.getD off #[]
      let mut picked? : Option Nat := none
      for idx in cands do
        if !used[idx]! then
          picked? := some idx
          break
      let some idx := picked?
        | throwError "fast_pull_sp: missing slot at offset 0x{String.ofList (Nat.toDigits 16 off)}"
      used := used.set! idx true
      pulledOrig := pulledOrig.push atoms[idx]!
      pulledNorm := pulledNorm.push (← normSpAtom baseExpr off atoms[idx]!)
    let mut rest : Array Expr := #[]
    for i in [:atoms.size] do
      if !used[i]! then rest := rest.push atoms[i]!
    let restE := mkSepChain rest
    let origTarget :=
      if grouped then mkApp2 (mkConst ``AtomSep.sepConj) (mkSepChain pulledOrig) restE
      else if rest.isEmpty then mkSepChain pulledOrig
      else mkSepChain (pulledOrig ++ rest)
    let normTarget :=
      if grouped then mkApp2 (mkConst ``AtomSep.sepConj) (mkSepChain pulledNorm) restE
      else if rest.isEmpty then mkSepChain pulledNorm
      else mkSepChain (pulledNorm ++ rest)
    let hPerm ← provePermEqAbstract rTail origTarget
    let hNorm ← mkExpectedTypeHint (← mkEqRefl normTarget) (← mkEq origTarget normTarget)
    let hEq ← mkEqTrans hPerm hNorm
    LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge.applyTailEq
      mvarId onExit pc ctxExpr regsAtom rTail normTarget post hEq

private meta def fastPrepSp16Core (mvarId0 : MVarId) (spExpr : Expr) (keepOffs uninitOffs : List Nat)
    (grouped : Bool) : MetaM MVarId := do
  let mvarId1 ← mvarId0.withContext <| AtomSep.SepTacImpl.withSepRecDepth do
    let (onExit, pc, ctxExpr, regsAtom, rTail, post) ←
      LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge.parseReachesTailGoal mvarId0
    let flat ← AtomSep.flattenSepConj rTail
    let atoms := flat.atoms
    let uninitSet : Std.HashSet Nat := uninitOffs.foldl (fun s o => s.insert o) {}
    let mut forgetIdxs : Array (Nat × Expr × Expr) := #[]
    let mut isForget : Array Bool := Array.replicate atoms.size false
    for i in [:atoms.size] do
      let hc := atoms[i]!.cleanupAnnotations
      if hc.isAppOfArity ``AtomSep.ptsTo 3 &&
         (hc.getArg! 1).cleanupAnnotations.isConstOf ``AtomSep.Dfrac.full then
        let bs := (hc.getArg! 2).cleanupAnnotations
        if bs.isAppOfArity ``AsmCore.leBytes128 1 || bs.isAppOfArity ``Arm64.leBytes128 1 then
          if let some off := extractAtomOff? spExpr atoms[i]! then
            if uninitSet.contains off then
              forgetIdxs := forgetIdxs.push (i, hc.getArg! 0, bs.getArg! 0)
              isForget := isForget.set! i true
    if forgetIdxs.isEmpty then return mvarId0
    let mut restAtoms : Array Expr := #[]
    for i in [:atoms.size] do
      if !isForget[i]! then restAtoms := restAtoms.push atoms[i]!
    let restE := mkSepChain restAtoms
    let bv64Ty := mkApp (mkConst ``BitVec) (mkNatLit 64)
    let bv128Ty := mkApp (mkConst ``BitVec) (mkNatLit 128)
    let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) bv64Ty bv128Ty
    let nat16 ← mkAppOptM ``OfNat.ofNat #[mkConst ``Nat, mkNatLit 16, none]
    let mut curPre := restE
    let mut curPost := restE
    let mut pairList := mkApp (mkConst ``List.nil [Level.zero]) pairTy
    for idx in [0 : forgetIdxs.size] do
      let (i, addrE, vE) := forgetIdxs[forgetIdxs.size - 1 - idx]!
      let origAtom := atoms[i]!
      let uAtom := mkApp2 (mkConst ``AtomSep.ptsToUninit) addrE nat16
      let pr := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) bv64Ty bv128Ty addrE vE
      pairList := mkApp3 (mkConst ``List.cons [Level.zero]) pairTy pr pairList
      curPre := mkApp2 (mkConst ``AtomSep.sepConj) origAtom curPre
      curPost := mkApp2 (mkConst ``AtomSep.sepConj) uAtom curPost
    let curBupd := mkApp2 (mkConst ``bupd_uninit16_list) pairList restE
    let hPerm ← provePermEqAbstract rTail curPre
    let gMid ← LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge.applyTailEq
      mvarId0 onExit pc ctxExpr regsAtom rTail curPre post hPerm
    let newPre := mkApp2 (mkConst ``AtomSep.sepConj) ctxExpr
      (mkApp2 (mkConst ``AtomSep.sepConj) regsAtom curPost)
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar
      (mkApp4 (mkConst ``Reaches) onExit pc newPre post) (← gMid.getTag)
    gMid.assign (mkAppN (mkConst ``reaches_bupd_tail)
      #[onExit, pc, ctxExpr, regsAtom, curPre, curPost, post, curBupd, nextMVar])
    return nextMVar.mvarId!
  fastPullSpCore mvarId1 spExpr (keepOffs ++ uninitOffs) grouped

end FastSpTree

local syntax (name := fastWrapTac) "fast_wrap " tactic : tactic

@[local tactic fastWrapTac]
private meta def elabFastWrap : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_wrap $t:tactic) => do
    let g ← Lean.Elab.Tactic.getMainGoal
    let mSeg ← g.withContext do Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
    Lean.Elab.Tactic.setGoals [mSeg.mvarId!]
    Lean.Elab.Tactic.evalTactic t
    let remaining ← Lean.Elab.Tactic.getGoals
    g.withContext do
      g.assign (← (rewriteAuxStepProof (← Lean.instantiateMVars mSeg)).run)
    Lean.Elab.Tactic.setGoals remaining
  | _ => Lean.Elab.throwUnsupportedSyntax

local syntax (name := fastPullSpGroupTac) "fast_pull_sp_group " term:max ppSpace "[" num,* "]" : tactic
local syntax (name := fastPullSp8GroupTac) "fast_pull_sp8_group " term:max ppSpace colGt num ppSpace colGt num : tactic
local syntax (name := fastPrepSp16Tac) "fast_prep_sp16 " term:max ppSpace "[" num,* "]" ppSpace "[" num,* "]" : tactic
local syntax (name := fastPrepSp16FlatTac) "fast_prep_sp16_flat " term:max ppSpace "[" num,* "]" ppSpace "[" num,* "]" : tactic

@[local tactic fastPullSpGroupTac]
private meta def elabFastPullSpGroup : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_pull_sp_group $base:term [$offs,*]) => Lean.Elab.Tactic.withMainContext do
    let baseExpr ← Lean.Elab.Tactic.elabTerm base none
    Lean.Elab.Tactic.replaceMainGoal [← fastPullSpCore (← Lean.Elab.Tactic.getMainGoal) baseExpr (offs.getElems.toList.map (·.getNat)) true]
  | _ => Lean.Elab.throwUnsupportedSyntax

@[local tactic fastPullSp8GroupTac]
private meta def elabFastPullSp8Group : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_pull_sp8_group $base:term $startOff:num $cnt:num) => Lean.Elab.Tactic.withMainContext do
    let baseExpr ← Lean.Elab.Tactic.elabTerm base none
    let s := startOff.getNat
    let offs := (List.range cnt.getNat).map (fun i => s + 8 * i)
    Lean.Elab.Tactic.replaceMainGoal [← fastPullSpCore (← Lean.Elab.Tactic.getMainGoal) baseExpr offs true]
  | _ => Lean.Elab.throwUnsupportedSyntax

@[local tactic fastPrepSp16Tac]
private meta def elabFastPrepSp16 : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_prep_sp16 $sp:term [$keep,*] [$uninit,*]) => Lean.Elab.Tactic.withMainContext do
    let spExpr ← Lean.Elab.Tactic.elabTerm sp none
    Lean.Elab.Tactic.replaceMainGoal [← fastPrepSp16Core (← Lean.Elab.Tactic.getMainGoal) spExpr
      (keep.getElems.toList.map (·.getNat)) (uninit.getElems.toList.map (·.getNat)) true]
  | _ => Lean.Elab.throwUnsupportedSyntax

@[local tactic fastPrepSp16FlatTac]
private meta def elabFastPrepSp16Flat : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_prep_sp16_flat $sp:term [$keep,*] [$uninit,*]) => Lean.Elab.Tactic.withMainContext do
    let spExpr ← Lean.Elab.Tactic.elabTerm sp none
    Lean.Elab.Tactic.replaceMainGoal [← fastPrepSp16Core (← Lean.Elab.Tactic.getMainGoal) spExpr
      (keep.getElems.toList.map (·.getNat)) (uninit.getElems.toList.map (·.getNat)) false]
  | _ => Lean.Elab.throwUnsupportedSyntax

private theorem bupd_hdrSpills_to_loopSpills {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rAfter : SepProp} {rb : MachineRegs} {sp : BitVec 64} {p01_0 p01_1 p23_0 p23_1 : KeccakState}
    {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ctx ∗ (regsOwn rb ∗ (encExtraLoopSpills sp p01_0 p01_1 p23_0 p23_1 ∗ rAfter))) post) :
    Reaches onExit pc (ctx ∗ (regsOwn rb ∗ (encExtraHdrSpills sp p01_0 p01_1 p23_0 p23_1 ∗ rAfter))) post := by
  unfold encExtraHdrSpills spDual spU16
  fast_prep_sp16 sp [0x470, 0x480, 0x490, 0x4a0, 0x4b0, 0x4c0, 0x4d0, 0x4f0, 0x6d0, 0x6e0, 0x6f0, 0x710, 0x720, 0x730, 0x740, 0x750, 0x760, 0x790, 0x7a0, 0x7b0, 0x7c0, 0x7f0, 0x810, 0x820, 0x840, 0x850, 0x860, 0x870, 0x880, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8d0, 0x8e0, 0x930, 0x940, 0x950, 0x960, 0x970, 0x980, 0x990, 0x9a0] [0x0f0, 0x100, 0x160, 0x170, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x460, 0x4e0, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x680, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x700, 0x770, 0x780, 0x7d0, 0x830, 0x8f0, 0x900, 0x910, 0x920]
  change Reaches onExit pc (ctx ∗ (regsOwn rb ∗ (encExtraLoopSpills sp p01_0 p01_1 p23_0 p23_1 ∗ rAfter))) post
  exact hcont

private theorem enc_extra_loop_row_from {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] (hctx : EncapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {rho : List (BitVec 8)} {i W : Nat}
    (hW : ∀ j < 4, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho i j) (W + 3))).length)
    {s0_0 s1_0 s2_0 s3_0 : KeccakState}
    (hs0 : s0_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 0)) (hs1 : s1_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 1))
    (hs2 : s2_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 2)) (hs3 : s3_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 3))
    {post : BitVec 64 → SepProp}
    (hcont : ∀ (rb' : MachineRegs) (extra' : Nat) (h0' h1' h2' h3' : List (BitVec 16)),
      EncPostSqueezeRegsLocal pl sp fp i rb' → RowClampedInv rho i extra' 256 256 256 256 h0' h1' h2' h3' →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3780#64)
        (ctx ∗ (regsOwn rb' ∗ (encRowScratchUninit sp ∗ cnts4 (sp + 0x60c0#64) 256 256 256 256 ∗
          slots4 (sp + 0x0a30#64) h0' h1' h2' h3' ∗ ptsToUninit (sp + 0x68c0#64) 672 ∗ R))) post) :
    ∀ (rem b d0 d1 d2 d3 : Nat) (h0 h1 h2 h3 : List (BitVec 16)) (rb : MachineRegs),
      W - b ≤ rem → EncPostSqueezeRegsLocal pl sp fp i rb →
      encExtraHdrVStateLocal rb (keccakPermuteN (b + 2) s0_0) (keccakPermuteN (b + 2) s1_0)
        (keccakPermuteN (b + 2) s2_0) (keccakPermuteN (b + 2) s3_0) →
      (d0 < 256 ∨ d1 < 256 ∨ d2 < 256 ∨ d3 < 256) → RowClampedInv rho i b d0 d1 d2 d3 h0 h1 h2 h3 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x29bc#64)
        (ctx ∗ (regsOwn rb ∗ (encExtraLoopSpills sp (keccakPermuteN (b + 2) s0_0)
          (keccakPermuteN (b + 2) s1_0) (keccakPermuteN (b + 2) s2_0) (keccakPermuteN (b + 2) s3_0) ∗
          cnts4 (sp + 0x60c0#64) d0 d1 d2 d3 ∗ slots4 (sp + 0x0a30#64) h0 h1 h2 h3 ∗
          ptsToUninit (sp + 0x68c0#64) 672 ∗ R))) post := by
  intro rem; induction rem with
  | zero =>
    intro b d0 d1 d2 d3 h0 h1 h2 h3 rb hrem _ _ hlt hinv
    have := row_extra_lt_budget hW hinv (by omega); omega
  | succ rem' ih =>
    intro b d0 d1 d2 d3 h0 h1 h2 h3 rb hrem hps hv hlt hinv
    have hltW : b < W := row_extra_lt_budget hW hinv (by omega)
    exact enc_extra_iter_ok hctx hsp16 hspBnd hs0 hs1 hs2 hs3 hps hv hinv
      (fun rb' h0' h1' h2' h3' hps' hinv' => hcont rb' (b + 1) h0' h1' h2' h3' hps' hinv')
      (fun rb' d0' d1' d2' d3' h0' h1' h2' h3' hps' hv' hlt' hinv' =>
        ih (b + 1) d0' d1' d2' d3' h0' h1' h2' h3' rb' (by omega) hps' hv' hlt' hinv')

private theorem swap_enc_loop_pre (ctx reg l c c4 s4 u70e0 u68c0 tail : SepProp) :
    (ctx ∗ (reg ∗ (l ∗ c ∗ c4 ∗ s4 ∗ u70e0 ∗ u68c0 ∗ tail))) ⊢ (ctx ∗ (reg ∗ (l ∗ c4 ∗ s4 ∗ u68c0 ∗ (c ∗ u70e0 ∗ tail)))) := by sep_perm
set_option maxHeartbeats 400000 in
theorem enc_row_term_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] (hpl : KyberSampleEncapsPlacement pl) (hctx : EncapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {dqE8 : Dfrac} {rho : List (BitVec 8)} {i : Nat} (hrow : RowTerminates rho i) (hrho : rho.length = 32)
    (hi : i < 4) {rb : MachineRegs} {post : BitVec 64 → SepProp} (hregs : EncRowRegs pl sp fp i rb)
    (hcont : ∀ (rb' : MachineRegs) (p0 p1 p2 p3 : List (BitVec 8)),
      rb'.sp = sp → rb'.x1 = BitVec.ofNat 64 (i + 1) → rb'.x19 = sp + 0x0a30#64 →
      rb'.x21 = pl.atomAddr keccakRcAtom.id → rb'.x24 = sp + 0x69c8#64 →
      rb'.x26 = sp + 0x60c0#64 → rb'.x27 = 544#64 → rb'.x29 = fp →
      EncSamplePolyOk rho i 0 p0 → EncSamplePolyOk rho i 1 p1 →
      EncSamplePolyOk rho i 2 p2 → EncSamplePolyOk rho i 3 p3 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x07cc#64)
        (ctx ∗ (regsOwn rb' ∗ (encRowConsts sp dqE8 rho ∗ encRowScratchUninit sp ∗
          ptsToUninit (sp + 0x60c0#64) 32 ∗ ptsToUninit (sp + 0x0a30#64) 2176 ∗
          ptsToUninit (sp + 0x68c0#64) 672 ∗ ptsToUninit (sp + 0x70e0#64) 2016 ∗
          ptsTo (sp + BitVec.ofNat 64 (0x3250 + 0x800 * i)) .full p0 ∗ ptsTo (sp + BitVec.ofNat 64 (0x3450 + 0x800 * i)) .full p1 ∗
          ptsTo (sp + BitVec.ofNat 64 (0x3650 + 0x800 * i)) .full p2 ∗ ptsTo (sp + BitVec.ofNat 64 (0x3850 + 0x800 * i)) .full p3 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x07e4#64)
      (ctx ∗ (regsOwn rb ∗ (encRowConsts sp dqE8 rho ∗ encRowScratchUninit sp ∗
        ptsToUninit (sp + 0x60c0#64) 32 ∗ ptsToUninit (sp + 0x0a30#64) 2176 ∗
        ptsToUninit (sp + 0x68c0#64) 672 ∗ ptsToUninit (sp + 0x70e0#64) 2016 ∗
        ptsTo (sp + BitVec.ofNat 64 (0x3250 + 0x800 * i)) .full (List.replicate 512 0#8) ∗ ptsTo (sp + BitVec.ofNat 64 (0x3450 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
        ptsTo (sp + BitVec.ofNat 64 (0x3650 + 0x800 * i)) .full (List.replicate 512 0#8) ∗ ptsTo (sp + BitVec.ofNat 64 (0x3850 + 0x800 * i)) .full (List.replicate 512 0#8) ∗ R))) post := by
  rw [← AtomSep.sepConj_assoc (ptsToUninit (sp + 0x68c0#64) 672) (ptsToUninit (sp + 0x70e0#64) 2016),
      AtomSep.sepConj_comm (ptsToUninit (sp + 0x68c0#64) 672) (ptsToUninit (sp + 0x70e0#64) 2016), AtomSep.sepConj_assoc]
  refine enc_absorb6_ok hpl hctx hsp16 hspBnd hrho hi hregs fun rbA hmA hvA => ?_
  refine enc_init3_ok hctx hsp16 hspBnd rfl rfl rfl rfl hmA hvA
    (fun rbD h0 h1 h2 h3 hpsD hinvD => Reaches.mono_pre (by sep_perm)
      (enc_row_copy_ok (dqE8 := dqE8) (R := encRowScratchUninit sp ∗ R) hpl hctx hsp16 hspBnd hrho hi hinvD hpsD
        fun rbOut p0 p1 p2 p3 hspO hx1O hx19O hx21O hx24O hx26O hx27O hx29O hp0 hp1 hp2 hp3 =>
          Reaches.mono_pre (by sep_perm) (hcont rbOut p0 p1 p2 p3 hspO hx1O hx19O hx21O hx24O hx26O hx27O hx29O hp0 hp1 hp2 hp3)))
    (fun rbM d0 d1 d2 d3 h0 h1 h2 h3 hpsM hvM hltM hinvM => ?_)
  rw [← AtomSep.sepConj_assoc (encRowConsts sp dqE8 rho) (encExtraHdrSpills _ _ _ _ _),
      AtomSep.sepConj_comm (encRowConsts sp dqE8 rho) (encExtraHdrSpills _ _ _ _ _), AtomSep.sepConj_assoc]
  refine bupd_hdrSpills_to_loopSpills ?_
  obtain ⟨W, hW⟩ := row_budget_of_rowTerminates hrow hrho
  exact Reaches.mono_pre (swap_enc_loop_pre _ _ _ _ _ _ _ _ _) (enc_extra_loop_row_from hctx hsp16 hspBnd hW rfl rfl rfl rfl
    (fun rbE _ h0' h1' h2' h3' hpsE hinvE => Reaches.mono_pre (by sep_perm)
      (enc_row_copy_ok (dqE8 := dqE8) (R := encRowScratchUninit sp ∗ R) hpl hctx hsp16 hspBnd hrho hi hinvE hpsE
        fun rbOut p0 p1 p2 p3 hspO hx1O hx19O hx21O hx24O hx26O hx27O hx29O hp0 hp1 hp2 hp3 =>
          Reaches.mono_pre (by sep_perm) (hcont rbOut p0 p1 p2 p3 hspO hx1O hx19O hx21O hx24O hx26O hx27O hx29O hp0 hp1 hp2 hp3)))
    W 0 d0 d1 d2 d3 h0 h1 h2 h3 rbM (by omega) hpsM hvM hltM hinvM)

set_option maxHeartbeats 400000 in
theorem enc_row_enter_hdr {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleEncapsPlacement pl) (hctx : EncapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {dqE8 : Dfrac} {rho : List (BitVec 8)} {i : Nat} (hdiv : ¬ RowTerminates rho i) (hrho : rho.length = 32)
    (hi : i < 4) {rb : MachineRegs} (hregs : EncRowRegs pl sp fp i rb) :
    Reaches (fun _ => False) (pl.atomAddr kyberEncapsNeonAtom.id + 0x07e4#64)
      (ctx ∗ (regsOwn rb ∗ (encRowConsts sp dqE8 rho ∗ encRowScratchUninit sp ∗
        ptsToUninit (sp + 0x60c0#64) 32 ∗ ptsToUninit (sp + 0x0a30#64) 2176 ∗
        ptsToUninit (sp + 0x68c0#64) 672 ∗ ptsToUninit (sp + 0x70e0#64) 2016 ∗
        ptsTo (sp + BitVec.ofNat 64 (0x3250 + 0x800 * i)) .full (List.replicate 512 0#8) ∗ ptsTo (sp + BitVec.ofNat 64 (0x3450 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
        ptsTo (sp + BitVec.ofNat 64 (0x3650 + 0x800 * i)) .full (List.replicate 512 0#8) ∗ ptsTo (sp + BitVec.ofNat 64 (0x3850 + 0x800 * i)) .full (List.replicate 512 0#8) ∗ R)))
      (fun pc => ⌜pc = pl.atomAddr kyberEncapsNeonAtom.id + 0x29bc#64⌝ ∗ EncLoopInv pl ctx sp fp rho i 0) := by
  rw [← AtomSep.sepConj_assoc (ptsToUninit (sp + 0x68c0#64) 672) (ptsToUninit (sp + 0x70e0#64) 2016),
      AtomSep.sepConj_comm (ptsToUninit (sp + 0x68c0#64) 672) (ptsToUninit (sp + 0x70e0#64) 2016), AtomSep.sepConj_assoc]
  refine enc_absorb6_ok hpl hctx hsp16 hspBnd hrho hi hregs fun rbA hmA hvA => ?_
  refine enc_init3_ok hctx hsp16 hspBnd rfl rfl rfl rfl hmA hvA
    (fun _ _ _ _ _ _ hinvD => False.elim (rowClampedInv_not_all256 hdiv hrho hinvD))
    (fun rbM d0 d1 d2 d3 h0 h1 h2 h3 hpsM hvM _ hinvM => ?_)
  rw [← AtomSep.sepConj_assoc (encRowConsts sp dqE8 rho) (encExtraHdrSpills _ _ _ _ _),
      AtomSep.sepConj_comm (encRowConsts sp dqE8 rho) (encExtraHdrSpills _ _ _ _ _), AtomSep.sepConj_assoc]
  refine bupd_hdrSpills_to_loopSpills ?_
  refine Reaches.mono_pre ?_
    (Reaches.refl_post (fun _ => False) (pl.atomAddr kyberEncapsNeonAtom.id + 0x29bc#64)
      (fun pc => ⌜pc = pl.atomAddr kyberEncapsNeonAtom.id + 0x29bc#64⌝ ∗ EncLoopInv pl ctx sp fp rho i 0))
  exact pure_sepConj_intro_left rfl (encLoopInv_intro hsp16 hspBnd hpsM hvM hinvM (by unfold rowPerm; sep_cancel))

section EncLoop
attribute [local irreducible] keccakF1600 keccakAbsorb

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
theorem enc_loop_mid {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : EncapsSampleCtx pl ctx) {sp fp : BitVec 64} {rho : List (BitVec 8)} (hrho : rho.length = 32)
    {i : Nat} (hdiv : ¬ RowTerminates rho i) (b : Nat) :
    Reaches (fun _ => False) (pl.atomAddr kyberEncapsNeonAtom.id + 0x29bc#64) (EncLoopInv pl ctx sp fp rho i b)
      (fun pc => ⌜pc = pl.atomAddr kyberEncapsNeonAtom.id + 0x2a08#64⌝ ∗
        LoopMid (pl.atomAddr kyberEncapsNeonAtom.id + 0x2a08#64)
          (pl.atomAddr kyberEncapsNeonAtom.id + 0x29bc#64) (EncLoopInv pl ctx sp fp rho i (b + 1))) := by
  conv in EncLoopInv pl ctx sp fp rho i b => unfold EncLoopInv rowPerm
  refine Reaches.exists_left fun rb => Reaches.exists_left fun d0 => Reaches.exists_left fun d1 =>
    Reaches.exists_left fun d2 => Reaches.exists_left fun d3 => Reaches.exists_left fun h0 =>
    Reaches.exists_left fun h1 => Reaches.exists_left fun h2 => Reaches.exists_left fun h3 =>
    Reaches.pure_left fun ⟨hsp16, hspBnd, hps, hv, hinv⟩ => ?_
  set s0_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 0) with hs0
  set s1_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 1) with hs1
  set s2_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 2) with hs2
  set s3_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 3) with hs3
  have hsp9b0 : sp.toNat + 0x9b0 ≤ 2 ^ 64 := by omega
  have hsp990 : sp.toNat + 0x990 ≤ 2 ^ 64 := by omega
  set p0 := keccakPermuteN (b + 2) s0_0; set p1 := keccakPermuteN (b + 2) s1_0
  set p2 := keccakPermuteN (b + 2) s2_0; set p3 := keccakPermuteN (b + 2) s3_0
  obtain ⟨hp0_succ, hblk0⟩ := shake128BlockAt_of_permute_succ (n := b + 2) (s := p0) (congrArg (keccakPermuteN (b + 2)) hs0)
  obtain ⟨hp1_succ, hblk1⟩ := shake128BlockAt_of_permute_succ (n := b + 2) (s := p1) (congrArg (keccakPermuteN (b + 2)) hs1)
  obtain ⟨hp2_succ, hblk2⟩ := shake128BlockAt_of_permute_succ (n := b + 2) (s := p2) (congrArg (keccakPermuteN (b + 2)) hs2)
  obtain ⟨hp3_succ, hblk3⟩ := shake128BlockAt_of_permute_succ (n := b + 2) (s := p3) (congrArg (keccakPermuteN (b + 2)) hs3)
  rw [← hs0] at hp0_succ; rw [← hs1] at hp1_succ; rw [← hs2] at hp2_succ; rw [← hs3] at hp3_succ
  have hu84 : ptsToUninit (sp + 0x68c0#64) 672 = KyberSampleStep0.uninit8Range sp 0x68c0 84 :=
    ptsToUninit_eq_uninit8Range (sp := sp) 0x68c0 84 (by decide)
  simp only [KyberSampleStep0.uninit8Range, Nat.reduceAdd] at hu84; rw [hu84]; clear hu84
  have hps0 := hps
  rcases hps with ⟨hsp, hx1, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx29⟩
  rcases hv with ⟨hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv11, hv13, hv14, hv15, hv16, hv17, hv18, hv20, hv21, hv22, hv23, hv25, hv26, hv28, hv29, hv30, hv31⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pstate, fpsr, ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hsp hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx29 hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 hv9 hv11 hv13 hv14 hv15 hv16 hv17 hv18 hv20 hv21 hv22 hv23 hv25 hv26 hv28 hv29 hv30 hv31
  cases hsp.symm; subst hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 hv9 hv11 hv13 hv14 hv15 hv16 hv17 hv18 hv20 hv21 hv22 hv23 hv25 hv26 hv28 hv29 hv30 hv31
  unfold encExtraLoopSpills spDual spU16; flat_sp
  refine enter_seg_block 0x29bc hctx.code (encPreK6Atom_sub pl) ?_
  fast_wrap (sym_sample_seg encPreK6Atom encPreK6Atom_len encPreK6Atom_norel encPreK6Atom_align hsp16 to 0x4c)
  refine bind_regs_code fun rbK6 hrbK6 => ?_
  exit_seg 0x29bc 0x4c; refine reaches_cut_loopMid ?_
  fast_prep_sp16 sp [0x850] [0x830, 0x860, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x930, 0x950, 0x960, 0x990, 0x9a0]
  refine step_keccak_block 0x2a08 hctx.code hctx.keccakRc (encK6Atom_sub pl) rfl (by decide) fun plSub6 hplSub6 hrcSub6 => ?_
  refine encK6_ok hsp16 hsp9b0 p0 p1 (by rw [hrbK6]) (by rw [hrbK6, hrcSub6]; exact hx21) (by rw [hrbK6])
    (by rw [hrbK6]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    fun rbA6 hk6 _ hvA6 => ?_
  refine exit_keccak_block 0x2a08 0x338 hplSub6 ?_
  have hpsA6 : EncPostSqueezeRegsLocal pl sp fp i rbA6 := ps_of_k6Keep (by rw [hrbK6]; exact hps0) hk6
  have hpsA6_cp := hpsA6
  rcases hpsA6 with ⟨hspA6, hx1A6, hx19A6, hx20A6, hx21A6, hx22A6, hx23A6, hx24A6, hx25A6, hx26A6, hx27A6, hx29A6⟩
  rcases hvA6 with ⟨w6_0, w6_1, w6_2, w6_3, w6_4, w6_5, w6_6, w6_7, w6_8, w6_9, w6_10, w6_11, w6_12, w6_13, w6_14, w6_15, w6_16, w6_17, w6_18, w6_19, w6_20, w6_21, w6_22, w6_23⟩
  rcases rbA6 with ⟨bx0, bx1, bx2, bx3, bx4, bx5, bx6, bx7, bx8, bx9, bx10, bx11, bx12, bx13, bx14, bx15, bx16, bx17, bx18, bx19, bx20, bx21, bx22, bx23, bx24, bx25, bx26, bx27, bx28, bx29, bx30, brsp, bpst, bfpsr, ⟨bv0, bv1, bv2, bv3, bv4, bv5, bv6, bv7, bv8, bv9, bv10, bv11, bv12, bv13, bv14, bv15, bv16, bv17, bv18, bv19, bv20, bv21, bv22, bv23, bv24, bv25, bv26, bv27, bv28, bv29, bv30, bv31⟩⟩
  dsimp only at hspA6 hx21A6 w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 w6_9 w6_10 w6_11 w6_12 w6_13 w6_14 w6_15 w6_16 w6_17 w6_18 w6_19 w6_20 w6_21 w6_22 w6_23
  cases hspA6.symm; subst w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 w6_9 w6_10 w6_11 w6_12 w6_13 w6_14 w6_15 w6_16 w6_17 w6_18 w6_19 w6_20 w6_21 w6_22 w6_23
  unfold encK6ExitMem; flat_sp
  refine enter_seg_block 0x2d40 hctx.code (encK6ToK7Atom_sub pl) ?_
  fast_wrap (sym_sample_seg encK6ToK7Atom encK6ToK7Atom_len encK6ToK7Atom_norel encK6ToK7Atom_align hsp16 to 0x14c)
  refine bind_regs_code fun rbK7 hrbK7 => ?_
  exit_seg 0x2d40 0x14c
  fast_prep_sp16 sp [0x840, 0x870, 0x880, 0x8d0, 0x8e0, 0x970, 0x980] [0x830, 0x8f0, 0x900, 0x910, 0x920, 0x940]
  refine step_keccak_block 0x2e8c hctx.code hctx.keccakRc (encK7Atom_sub pl) rfl (by decide) fun plSub7 hplSub7 hrcSub7 => ?_
  refine encK7_ok hsp16 hsp990 p2 p3 (by rw [hrbK7]) (by rw [hrbK7, hrcSub7]; exact hx21A6) (by rw [hrbK7])
    (by rw [hrbK7]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    fun rbA7 hk7 _ hvA7 => ?_
  refine exit_keccak_block 0x2e8c 0x33c hplSub7 ?_
  obtain ⟨hpsA7, hx8A7, hx9A7⟩ := ps_of_k7Keep (by rw [hrbK7]; exact hpsA6_cp) hk7
  rw [hrbK7] at hx8A7 hx9A7
  rcases hpsA7 with ⟨hspA7, hx1A7, hx19A7, hx20A7, hx21A7, hx22A7, hx23A7, hx24A7, hx25A7, hx26A7, hx27A7, hx29A7⟩
  rcases hvA7 with ⟨w7_0, w7_1, w7_2, w7_3, w7_4, w7_5, w7_6, w7_7, w7_8, w7_9, w7_10, w7_11, w7_12, w7_13, w7_14, w7_15, w7_16, w7_17⟩
  rcases rbA7 with ⟨cx0, cx1, cx2, cx3, cx4, cx5, cx6, cx7, cx8, cx9, cx10, cx11, cx12, cx13, cx14, cx15, cx16, cx17, cx18, cx19, cx20, cx21, cx22, cx23, cx24, cx25, cx26, cx27, cx28, cx29, cx30, crsp, cpst, cfpsr, ⟨cv0, cv1, cv2, cv3, cv4, cv5, cv6, cv7, cv8, cv9, cv10, cv11, cv12, cv13, cv14, cv15, cv16, cv17, cv18, cv19, cv20, cv21, cv22, cv23, cv24, cv25, cv26, cv27, cv28, cv29, cv30, cv31⟩⟩
  dsimp only at hspA7 hx1A7 hx19A7 hx20A7 hx21A7 hx22A7 hx23A7 hx24A7 hx25A7 hx26A7 hx27A7 hx29A7 hx8A7 hx9A7 w7_0 w7_1 w7_2 w7_3 w7_4 w7_5 w7_6 w7_7 w7_8 w7_9 w7_10 w7_11 w7_12 w7_13 w7_14 w7_15 w7_16 w7_17
  cases hspA7.symm; subst hx8A7 hx9A7 hx22A7 hx23A7 hx24A7 w7_0 w7_1 w7_2 w7_3 w7_4 w7_5 w7_6 w7_7 w7_8 w7_9 w7_10 w7_11 w7_12 w7_13 w7_14 w7_15 w7_16 w7_17
  unfold encK7ExitMem KyberSampleKeccakEnc.encK7Mem; flat_sp
  refine enter_seg_block 0x31c8 hctx.code (encExtraSqzAtom_sub pl) ?_
  fast_wrap (sym_sqz_seg encExtraSqzAtom encExtraSqzAtom_len encExtraSqzAtom_norel encExtraSqzAtom_align hsp16 to 0x1a8)
  refine bind_regs_code fun rbSqz hrbSqz => ?_
  exit_seg 0x31c8 0x1a8; flat_sp; dsimp +zetaDelta only
  simp only [lane64_simdZip1_2d, lane64_simdZip2_2d, lane64_dualLane,
    KyberSampleEncaps2a.lane64_zext64_fin0, Fin.val_zero, Fin.val_one, Nat.reduceEqDiff, ↓reduceIte]
  fast_pull_sp8_group sp 0x68c0 21; change Reaches _ _ (ctx ∗ (regsOwn rbSqz ∗ (rate21LanesAt sp 0x68c0 (keccakF1600 p0) ∗ _))) _
  rw [fold_rate21LanesAt, hblk0]; fast_pull_sp8_group sp 0x6968 21
  change Reaches _ _ (ctx ∗ (regsOwn rbSqz ∗ (rate21LanesAt sp 0x6968 (keccakF1600 p1) ∗ _))) _
  rw [fold_rate21LanesAt, hblk1]; fast_pull_sp8_group sp 0x6a10 21
  change Reaches _ _ (ctx ∗ (regsOwn rbSqz ∗ (rate21LanesAt sp 0x6a10 (keccakF1600 p2) ∗ _))) _
  rw [fold_rate21LanesAt, hblk2]; fast_pull_sp8_group sp 0x6ab8 21
  change Reaches _ _ (ctx ∗ (regsOwn rbSqz ∗ (rate21LanesAt sp 0x6ab8 (keccakF1600 p3) ∗ _))) _
  rw [fold_rate21LanesAt, hblk3]
  have hps_sqz : EncPostSqueezeRegsLocal pl sp fp i rbSqz := by
    rw [hrbSqz]; exact ⟨rfl, hx1A7, hx19A7, hx20A7, hx21A7, rfl, by dsimp only; bv_omega, rfl, hx25A7, hx26A7, hx27A7, hx29A7⟩
  rw [cnts4_60c0_eq sp d0 d1 d2 d3, slots4_0a30_eq sp h0 h1 h2 h3]
  fast_pull_sp_group sp [0x0a30, 0x0c50, 0x0e70, 0x1090]; rw [← slots4_0a30_eq sp h0 h1 h2 h3]
  fast_pull_sp_group sp [0x68c0, 0x6968, 0x6a10, 0x6ab8]; rw [KyberSampleEncaps2a.fold_sqz4_168]
  fast_pull_sp_group sp [0x60c0, 0x60c8, 0x60d0, 0x60d8]; rw [← cnts4_60c0_eq sp d0 d1 d2 d3]
  refine enter_sub3_block 0x3370 hctx.code (rejWrapEnc2Atom_sub pl) ?_
  refine rejWrap_enc2_ok (sp_off_no_wrap hspBnd (by decide)) (sp_off_no_wrap hspBnd (by decide))
    (shake128BlockAt_length _ _) (shake128BlockAt_length _ _) (shake128BlockAt_length _ _) (shake128BlockAt_length _ _)
    hinv.1.1 hinv.2.1.1 hinv.2.2.1.1 hinv.2.2.2.1
    (by rw [hrbSqz]) (by rw [hrbSqz]; dsimp only; bv_omega) (by rw [hrbSqz]; exact hx26A7)
    (by rw [hrbSqz]; exact hx19A7) (by rw [hrbSqz]; exact hx27A7) fun rbW hkW hr0 hr1 hr2 hr3 => ?_
  refine exit_wrap2_block 0x3370 0x334 ?_
  refine KyberSampleEncaps2a.bupd_sqz4_168_to_uninit
    (shake128BlockAt_length _ _) (shake128BlockAt_length _ _) (shake128BlockAt_length _ _) (shake128BlockAt_length _ _) ?_
  have hpsW : EncPostSqueezeRegsLocal pl sp fp i rbW := ps_of_wrapKeep hps_sqz hkW
  have hsimdW : rbW.simd = rbSqz.simd := hkW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [cnts4_60c0_eq sp]
  fast_pull_sp_group sp [0x470, 0x480, 0x490, 0x4b0, 0x4c0, 0x4d0, 0x4f0, 0x6d0, 0x720, 0x740, 0x750, 0x820, 0x860, 0x8a0, 0x8b0, 0x8c0, 0x930, 0x960, 0x990, 0x9a0]
  change Reaches _ _ (ctx ∗ (regsOwn rbW ∗ (clamp2ReadEnc sp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∗ _))) _
  fast_prep_sp16 sp [] [0x4a0, 0x710, 0x790, 0x7a0, 0x7c0, 0x7f0, 0x810, 0x940]
  change Reaches _ _ (ctx ∗ (regsOwn rbW ∗ (clamp2WriteUninitEnc sp ∗ _))) _
  fast_pull_sp_group sp [0x60c0, 0x60c8, 0x60d0, 0x60d8]; rw [← cnts4_60c0_eq sp]
  refine enter_sub3_block 0x36a4 hctx.code (rejClampEnc2Atom_sub pl) ?_
  refine rejClampEnc2_ok hsp16 hr0 hr1 hr2 hr3 hpsW.1 hpsW.2.2.2.2.2.2.2.2.1
    (fun _ _ _ hc0 hc1 hc2 hc3 => ?_) (fun rbM hkM hsimdM _ _ _ _ _ => ?_)
  · rw [← parseRej12Candidates_shake128FirstBlocks_succ] at hc0 hc1 hc2 hc3
    exact False.elim (rowClampedInv_not_all256 hdiv hrho (extra := b + 1) ⟨hc0, hc1, hc2, hc3⟩)
  · refine exit_clamp2_more 0x36a4 0xce8 (by decide) ?_
    have hvM : encExtraHdrVStateLocal rbM (keccakPermuteN (b + 3) s0_0) (keccakPermuteN (b + 3) s1_0)
        (keccakPermuteN (b + 3) s2_0) (keccakPermuteN (b + 3) s3_0) := by
      rw [← hp0_succ, ← hp1_succ, ← hp2_succ, ← hp3_succ]
      unfold encExtraHdrVStateLocal; rw [hsimdM, hsimdW, hrbSqz]; dsimp +zetaDelta only [KyberSampleClamp.clamp2Simd]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    unfold clamp2WrittenEnc clamp2ReadEnc
    rw [hsimdW, hrbSqz]; dsimp +zetaDelta only; rw [hp0_succ, hp1_succ, hp2_succ, hp3_succ]
    fast_prep_sp16 sp [0x470, 0x480, 0x490, 0x4a0, 0x4b0, 0x4c0, 0x4d0, 0x4f0, 0x6d0, 0x6e0, 0x6f0, 0x710, 0x720, 0x730, 0x740, 0x750, 0x760, 0x790, 0x7a0, 0x7b0, 0x7c0, 0x7f0, 0x810, 0x820, 0x840, 0x850, 0x860, 0x870, 0x880, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8d0, 0x8e0, 0x930, 0x940, 0x950, 0x960, 0x970, 0x980, 0x990, 0x9a0] [0x0f0, 0x100, 0x160, 0x170, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x460, 0x4e0, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x680, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x700, 0x770, 0x780, 0x7d0, 0x830, 0x8f0, 0x900, 0x910, 0x920]
    change Reaches (fun _ => False) (pl.atomAddr kyberEncapsNeonAtom.id + 0x29bc#64) (ctx ∗ (regsOwn rbM ∗
      (encExtraLoopSpills sp (keccakPermuteN (b + 3) s0_0) (keccakPermuteN (b + 3) s1_0)
        (keccakPermuteN (b + 3) s2_0) (keccakPermuteN (b + 3) s3_0) ∗ _))) _
    refine Reaches.mono_pre ?_
      (Reaches.refl_post (fun _ => False) (pl.atomAddr kyberEncapsNeonAtom.id + 0x29bc#64)
        (fun pc => ⌜pc = pl.atomAddr kyberEncapsNeonAtom.id + 0x29bc#64⌝ ∗ EncLoopInv pl ctx sp fp rho i (b + 1)))
    have hvM' : encExtraHdrVStateLocal rbM (rowPerm rho i (b + 1) 0) (rowPerm rho i (b + 1) 1)
        (rowPerm rho i (b + 1) 2) (rowPerm rho i (b + 1) 3) := by
      unfold rowPerm; rw [show (b + 1) + 2 = b + 3 by omega, ← hs0, ← hs1, ← hs2, ← hs3]; exact hvM
    rw [show b + 3 = (b + 1) + 2 by omega, hs0, hs1, hs2, hs3]
    change _ ⊢ _ ∗ EncLoopInv pl ctx sp fp rho i (b + 1)
    exact pure_sepConj_intro_left rfl (encLoopInv_intro hsp16 hspBnd (ps_of_clampKeep hpsW hkM) hvM'
      ⟨rej_extra1_clamped i 0 b hinv.1 rfl, rej_extra1_clamped i 1 b hinv.2.1 rfl,
       rej_extra1_clamped i 2 b hinv.2.2.1 rfl, rej_extra1_clamped i 3 b hinv.2.2.2 rfl⟩
      (by unfold rowPerm; sep_perm))

end EncLoop

/-! ## 3. Decaps Row Steppers & Non-Terminating Loop (`+0x632c ↔ +0x6378`) -/

@[expose] def DecLoopInv (pl : LinkPlacement) (ctx : SepProp) (sp fp : BitVec 64)
    (rho : List (BitVec 8)) (i r : Nat) : SepProp :=
  ∃ₛ (rb : MachineRegs) (d0 d1 d2 d3 : Nat) (h0 h1 h2 h3 : List (BitVec 16)),
    ⌜sp.toNat % 16 = 0 ∧ sp.toNat + 0x8000 ≤ 2 ^ 64 ∧ DecPostSqueezeRegs pl sp fp i rb ∧
      decExtraHdrVState rb (rowPerm rho i r 0) (rowPerm rho i r 1) (rowPerm rho i r 2) (rowPerm rho i r 3) ∧
      RowClampedInv rho i r d0 d1 d2 d3 h0 h1 h2 h3⌝ ∗
    (ctx ∗ (regsOwn rb ∗
      (decExtraHdrSpills sp (rowPerm rho i r 0) (rowPerm rho i r 1) (rowPerm rho i r 2) (rowPerm rho i r 3) ∗
      cnts4 (sp + 0x6750#64) d0 d1 d2 d3 ∗ slots4 (sp + 0x10c0#64) h0 h1 h2 h3 ∗
      ptsToUninit (sp + 0x6f50#64) 672 ∗ emp)))

theorem decLoopInv_intro {pl : LinkPlacement} {ctx P : SepProp} {sp fp : BitVec 64}
    {rho : List (BitVec 8)} {i r d0 d1 d2 d3 : Nat} {h0 h1 h2 h3 : List (BitVec 16)} {rb : MachineRegs}
    (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    (hps : DecPostSqueezeRegs pl sp fp i rb)
    (hv : decExtraHdrVState rb (rowPerm rho i r 0) (rowPerm rho i r 1) (rowPerm rho i r 2) (rowPerm rho i r 3))
    (hinv : RowClampedInv rho i r d0 d1 d2 d3 h0 h1 h2 h3)
    (hmem : P ⊢ ctx ∗ (regsOwn rb ∗
      (decExtraHdrSpills sp (rowPerm rho i r 0) (rowPerm rho i r 1) (rowPerm rho i r 2) (rowPerm rho i r 3) ∗
      cnts4 (sp + 0x6750#64) d0 d1 d2 d3 ∗ slots4 (sp + 0x10c0#64) h0 h1 h2 h3 ∗
      ptsToUninit (sp + 0x6f50#64) 672 ∗ emp))) :
    P ⊢ DecLoopInv pl ctx sp fp rho i r := by
  unfold DecLoopInv
  refine Entails.trans ?_ (sepExists_intro _ rb); refine Entails.trans ?_ (sepExists_intro _ d0)
  refine Entails.trans ?_ (sepExists_intro _ d1); refine Entails.trans ?_ (sepExists_intro _ d2)
  refine Entails.trans ?_ (sepExists_intro _ d3); refine Entails.trans ?_ (sepExists_intro _ h0)
  refine Entails.trans ?_ (sepExists_intro _ h1); refine Entails.trans ?_ (sepExists_intro _ h2)
  refine Entails.trans ?_ (sepExists_intro _ h3)
  exact pure_sepConj_intro_left ⟨hsp16, hspBnd, hps, hv, hinv⟩ hmem

private theorem dec_extra_loop_row_from {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] (hctx : DecapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {rho : List (BitVec 8)} {i W : Nat}
    (hW : ∀ j < 4, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho i j) (W + 3))).length)
    {s0_0 s1_0 s2_0 s3_0 : KeccakState}
    (hs0 : s0_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 0)) (hs1 : s1_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 1))
    (hs2 : s2_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 2)) (hs3 : s3_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 3))
    {post : BitVec 64 → SepProp}
    (hcont : ∀ (rb' : MachineRegs) (extra' : Nat) (h0' h1' h2' h3' : List (BitVec 16)),
      DecPostSqueezeRegs pl sp fp i rb' → RowClampedInv rho i extra' 256 256 256 256 h0' h1' h2' h3' →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x70f0#64)
        (ctx ∗ (regsOwn rb' ∗ (decRowScratchUninit sp ∗ cnts4 (sp + 0x6750#64) 256 256 256 256 ∗
          slots4 (sp + 0x10c0#64) h0' h1' h2' h3' ∗ ptsToUninit (sp + 0x6f50#64) 672 ∗ R))) post) :
    ∀ (rem extra d0 d1 d2 d3 : Nat) (h0 h1 h2 h3 : List (BitVec 16)) (rb : MachineRegs),
      W - extra ≤ rem → DecPostSqueezeRegs pl sp fp i rb →
      decExtraHdrVState rb (keccakPermuteN (extra + 2) s0_0) (keccakPermuteN (extra + 2) s1_0)
        (keccakPermuteN (extra + 2) s2_0) (keccakPermuteN (extra + 2) s3_0) →
      (d0 < 256 ∨ d1 < 256 ∨ d2 < 256 ∨ d3 < 256) → RowClampedInv rho i extra d0 d1 d2 d3 h0 h1 h2 h3 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x632c#64)
        (ctx ∗ (regsOwn rb ∗ (decExtraHdrSpills sp (keccakPermuteN (extra + 2) s0_0)
          (keccakPermuteN (extra + 2) s1_0) (keccakPermuteN (extra + 2) s2_0) (keccakPermuteN (extra + 2) s3_0) ∗
          cnts4 (sp + 0x6750#64) d0 d1 d2 d3 ∗ slots4 (sp + 0x10c0#64) h0 h1 h2 h3 ∗
          ptsToUninit (sp + 0x6f50#64) 672 ∗ R))) post := by
  intro rem; induction rem with
  | zero =>
    intro extra d0 d1 d2 d3 h0 h1 h2 h3 rb hrem _ _ hlt hinv
    have := row_extra_lt_budget hW hinv (by omega); omega
  | succ rem' ih =>
    intro extra d0 d1 d2 d3 h0 h1 h2 h3 rb hrem hps hv hlt hinv
    have hltW : extra < W := row_extra_lt_budget hW hinv (by omega)
    exact dec_extra_step_ok hctx hsp16 hspBnd hs0 hs1 hs2 hs3 hps hv hinv
      (fun rb' h0' h1' h2' h3' hps' hinv' => hcont rb' (extra + 1) h0' h1' h2' h3' hps' hinv')
      (fun rb' d0' d1' d2' d3' h0' h1' h2' h3' hps' hv' hlt' hinv' =>
        ih (extra + 1) d0' d1' d2' d3' h0' h1' h2' h3' rb' (by omega) hps' hv' hlt' hinv')

private theorem swap_dec_loop_pre (ctx reg c l c4 s4 h7 u7 u6f50 tail : SepProp) :
    (ctx ∗ (reg ∗ (c ∗ l ∗ c4 ∗ s4 ∗ h7 ∗ u7 ∗ u6f50 ∗ tail))) ⊢ (ctx ∗ (reg ∗ (l ∗ c4 ∗ s4 ∗ u6f50 ∗ (c ∗ h7 ∗ u7 ∗ tail)))) := by sep_perm
set_option maxHeartbeats 400000 in
theorem dec_row_term_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] (hpl : KyberSampleDecapsPlacement pl) (hctx : DecapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {dq108 : Dfrac} {rho : List (BitVec 8)} {i : Nat} (hrow : RowTerminates rho i) (hrho : rho.length = 32)
    (hi : i < 4) {rb : MachineRegs} {post : BitVec 64 → SepProp} (hregs : DecRowRegs pl sp fp i rb)
    (hcont : ∀ (rb' : MachineRegs) (p0 p1 p2 p3 : List (BitVec 8)),
      rb'.sp = sp → rb'.x1 = BitVec.ofNat 64 (i + 1) → rb'.x19 = pl.atomAddr keccakRcAtom.id →
      rb'.x20 = sp + 0x7058#64 → rb'.x22 = sp + 0x10c0#64 → rb'.x24 = sp + 0x6750#64 →
      rb'.x27 = 544#64 → rb'.x29 = fp →
      DecSamplePolyOk rho i 0 p0 → DecSamplePolyOk rho i 1 p1 →
      DecSamplePolyOk rho i 2 p2 → DecSamplePolyOk rho i 3 p3 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x412c#64)
        (ctx ∗ (regsOwn rb' ∗ (decRowConsts sp dq108 rho ∗ decRowScratchUninit sp ∗
          ptsToUninit (sp + 0x6750#64) 32 ∗ ptsToUninit (sp + 0x10c0#64) 2176 ∗
          ptsToUninit (sp + 0x6f50#64) 672 ∗ ptsToUninit (sp + 0x7770#64) 2016 ∗
          ptsTo (sp + BitVec.ofNat 64 (0x38e0 + 0x800 * i)) .full p0 ∗ ptsTo (sp + BitVec.ofNat 64 (0x3ae0 + 0x800 * i)) .full p1 ∗
          ptsTo (sp + BitVec.ofNat 64 (0x3ce0 + 0x800 * i)) .full p2 ∗ ptsTo (sp + BitVec.ofNat 64 (0x3ee0 + 0x800 * i)) .full p3 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x4144#64)
      (ctx ∗ (regsOwn rb ∗ (decRowConsts sp dq108 rho ∗ decRowScratchUninit sp ∗
        ptsToUninit (sp + 0x6750#64) 32 ∗ ptsToUninit (sp + 0x10c0#64) 2176 ∗
        ptsToUninit (sp + 0x6f50#64) 672 ∗ ptsToUninit (sp + 0x7770#64) 2016 ∗
        ptsTo (sp + BitVec.ofNat 64 (0x38e0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗ ptsTo (sp + BitVec.ofNat 64 (0x3ae0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
        ptsTo (sp + BitVec.ofNat 64 (0x3ce0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗ ptsTo (sp + BitVec.ofNat 64 (0x3ee0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗ R))) post := by
  rw [← AtomSep.sepConj_assoc (ptsToUninit (sp + 0x6f50#64) 672) (ptsToUninit (sp + 0x7770#64) 2016),
      AtomSep.sepConj_comm (ptsToUninit (sp + 0x6f50#64) 672) (ptsToUninit (sp + 0x7770#64) 2016), AtomSep.sepConj_assoc]
  refine dec_absorb6_ok hpl hctx hsp16 hspBnd hrho hi hregs fun rbA hmA hvA => ?_
  refine dec_init3_ok hctx hsp16 hspBnd rfl rfl rfl rfl hmA hvA
    (fun rbD hdr8 h0 h1 h2 h3 hhdr8 hpsD hinvD => Reaches.mono_pre (by sep_perm)
      (dec_row_copy_ok (dq108 := dq108) (R := decRowScratchUninit sp ∗ R) hpl hctx hsp16 hspBnd hrho hhdr8 hi hinvD hpsD
        fun rbOut p0 p1 p2 p3 hspO hx1O hx19O hx20O hx22O hx24O hx27O hx29O hp0 hp1 hp2 hp3 =>
          Reaches.mono_pre (by sep_perm) (hcont rbOut p0 p1 p2 p3 hspO hx1O hx19O hx20O hx22O hx24O hx27O hx29O hp0 hp1 hp2 hp3)))
    (fun rbM hdr8 d0 d1 d2 d3 h0 h1 h2 h3 hhdr8 hpsM hvM hltM hinvM => ?_)
  obtain ⟨W, hW⟩ := row_budget_of_rowTerminates hrow hrho
  exact Reaches.mono_pre (swap_dec_loop_pre _ _ _ _ _ _ _ _ _ _) (dec_extra_loop_row_from hctx hsp16 hspBnd hW rfl rfl rfl rfl
    (fun rbE _ h0' h1' h2' h3' hpsE hinvE => Reaches.mono_pre (by sep_perm)
      (dec_row_copy_ok (dq108 := dq108) (R := decRowScratchUninit sp ∗ R) hpl hctx hsp16 hspBnd hrho hhdr8 hi hinvE hpsE
        fun rbOut p0 p1 p2 p3 hspO hx1O hx19O hx20O hx22O hx24O hx27O hx29O hp0 hp1 hp2 hp3 =>
          Reaches.mono_pre (by sep_perm) (hcont rbOut p0 p1 p2 p3 hspO hx1O hx19O hx20O hx22O hx24O hx27O hx29O hp0 hp1 hp2 hp3)))
    W 0 d0 d1 d2 d3 h0 h1 h2 h3 rbM (by omega) hpsM hvM hltM hinvM)

set_option maxHeartbeats 400000 in
theorem dec_row_enter_hdr {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleDecapsPlacement pl) (hctx : DecapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {dq108 : Dfrac} {rho : List (BitVec 8)} {i : Nat} (hdiv : ¬ RowTerminates rho i) (hrho : rho.length = 32)
    (hi : i < 4) {rb : MachineRegs} (hregs : DecRowRegs pl sp fp i rb) :
    Reaches (fun _ => False) (pl.atomAddr kyberDecapsNeonAtom.id + 0x4144#64)
      (ctx ∗ (regsOwn rb ∗ (decRowConsts sp dq108 rho ∗ decRowScratchUninit sp ∗
        ptsToUninit (sp + 0x6750#64) 32 ∗ ptsToUninit (sp + 0x10c0#64) 2176 ∗
        ptsToUninit (sp + 0x6f50#64) 672 ∗ ptsToUninit (sp + 0x7770#64) 2016 ∗
        ptsTo (sp + BitVec.ofNat 64 (0x38e0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗ ptsTo (sp + BitVec.ofNat 64 (0x3ae0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
        ptsTo (sp + BitVec.ofNat 64 (0x3ce0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗ ptsTo (sp + BitVec.ofNat 64 (0x3ee0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗ R)))
      (fun pc => ⌜pc = pl.atomAddr kyberDecapsNeonAtom.id + 0x632c#64⌝ ∗ DecLoopInv pl ctx sp fp rho i 0) := by
  rw [← AtomSep.sepConj_assoc (ptsToUninit (sp + 0x6f50#64) 672) (ptsToUninit (sp + 0x7770#64) 2016),
      AtomSep.sepConj_comm (ptsToUninit (sp + 0x6f50#64) 672) (ptsToUninit (sp + 0x7770#64) 2016), AtomSep.sepConj_assoc]
  refine dec_absorb6_ok hpl hctx hsp16 hspBnd hrho hi hregs fun rbA hmA hvA => ?_
  refine dec_init3_ok hctx hsp16 hspBnd rfl rfl rfl rfl hmA hvA
    (fun _ _ _ _ _ _ _ _ hinvD => False.elim (rowClampedInv_not_all256 hdiv hrho hinvD))
    (fun rbM _ d0 d1 d2 d3 h0 h1 h2 h3 _ hpsM hvM _ hinvM => ?_)
  refine Reaches.mono_pre ?_
    (Reaches.refl_post (fun _ => False) (pl.atomAddr kyberDecapsNeonAtom.id + 0x632c#64)
      (fun pc => ⌜pc = pl.atomAddr kyberDecapsNeonAtom.id + 0x632c#64⌝ ∗ DecLoopInv pl ctx sp fp rho i 0))
  exact pure_sepConj_intro_left rfl (decLoopInv_intro hsp16 hspBnd hpsM hvM hinvM (by unfold rowPerm; sep_cancel))

section DecLoop
attribute [local irreducible] keccakF1600 keccakAbsorb Arm64.leBytes64 Arm64.leBytes128
  Ntt1024Base.simdZip1_2d Ntt1024Base.simdZip2_2d
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak.keccakExtractRate shake128BlockAt

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
theorem dec_loop_mid {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : DecapsSampleCtx pl ctx) {sp fp : BitVec 64} {rho : List (BitVec 8)} (hrho : rho.length = 32)
    {i : Nat} (hdiv : ¬ RowTerminates rho i) (extra : Nat) :
    Reaches (fun _ => False) (pl.atomAddr kyberDecapsNeonAtom.id + 0x632c#64) (DecLoopInv pl ctx sp fp rho i extra)
      (fun pc => ⌜pc = pl.atomAddr kyberDecapsNeonAtom.id + 0x6378#64⌝ ∗
        LoopMid (pl.atomAddr kyberDecapsNeonAtom.id + 0x6378#64)
          (pl.atomAddr kyberDecapsNeonAtom.id + 0x632c#64) (DecLoopInv pl ctx sp fp rho i (extra + 1))) := by
  conv in DecLoopInv pl ctx sp fp rho i extra => unfold DecLoopInv rowPerm
  refine Reaches.exists_left fun rb => Reaches.exists_left fun d0 => Reaches.exists_left fun d1 =>
    Reaches.exists_left fun d2 => Reaches.exists_left fun d3 => Reaches.exists_left fun h0 =>
    Reaches.exists_left fun h1 => Reaches.exists_left fun h2 => Reaches.exists_left fun h3 =>
    Reaches.pure_left fun ⟨hsp16, hspBnd, hps, hv, hinv⟩ => ?_
  set s0_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 0) with hs0
  set s1_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 1) with hs1
  set s2_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 2) with hs2
  set s3_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho i 3) with hs3
  have hspA00 : sp.toNat + 0xa00 ≤ 2 ^ 64 := by omega
  have hsp9e0 : sp.toNat + 0x9e0 ≤ 2 ^ 64 := by omega
  set p01_0 := keccakPermuteN (extra + 2) s0_0; set p01_1 := keccakPermuteN (extra + 2) s1_0
  set p23_0 := keccakPermuteN (extra + 2) s2_0; set p23_1 := keccakPermuteN (extra + 2) s3_0
  have hb0_succ := shake128BlockAt_of_permute_succ (n := extra + 2) (show p01_0 = keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho i 0)) by rw [← hs0])
  have hb1_succ := shake128BlockAt_of_permute_succ (n := extra + 2) (show p01_1 = keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho i 1)) by rw [← hs1])
  have hb2_succ := shake128BlockAt_of_permute_succ (n := extra + 2) (show p23_0 = keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho i 2)) by rw [← hs2])
  have hb3_succ := shake128BlockAt_of_permute_succ (n := extra + 2) (show p23_1 = keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho i 3)) by rw [← hs3])
  rcases hps with ⟨hsp, hx1, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx29⟩
  rcases hv with ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w11, w13, w14, w15, w16, w17, w18, w20, w21, w22, w23, w25, w26, w28, w29, w30, w31⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pstate, fpsr, ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hsp hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx29 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w11 w13 w14 w15 w16 w17 w18 w20 w21 w22 w23 w25 w26 w28 w29 w30 w31
  cases hsp.symm; subst w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w11 w13 w14 w15 w16 w17 w18 w20 w21 w22 w23 w25 w26 w28 w29 w30 w31
  unfold decExtraHdrSpills spDual spU16; flat_sp
  refine enter_seg_block 0x632c hctx.code (decExtraPreK6Atom_sub pl) ?_
  fast_wrap (sym_sample_seg decExtraPreK6Atom decExtraPreK6Atom_len decExtraPreK6Atom_norel decExtraPreK6Atom_align hsp16 to 0x4c)
  refine bind_regs_code fun rbK6 hrbK6 => ?_
  exit_seg 0x632c 0x4c; refine reaches_cut_loopMid ?_
  fast_prep_sp16 sp [0x8a0] [0x880, 0x8b0, 0x8e0, 0x8f0, 0x900, 0x910, 0x980, 0x9a0, 0x9b0, 0x9e0, 0x9f0]
  refine step_keccak_block 0x6378 hctx.code hctx.keccakRc (decK6Atom_sub pl) rfl (by decide) fun plSub6 hplSub6 hrcSub6 => ?_
  refine decK6_ok hsp16 hspA00 p01_0 p01_1 (by rw [hrbK6]) (by rw [hrbK6, hrcSub6]; exact hx19) (by rw [hrbK6])
    (by rw [hrbK6]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    fun rbA6 hk6 _ hvA6 => ?_
  refine exit_keccak_block 0x6378 0x338 hplSub6 ?_
  have hpsA6 : DecPostSqueezeRegs pl sp fp i rbA6 := by
    rcases hk6 with ⟨_, h1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h19, h20, h21, h22, h23, h24, h25, h26, h27, _, h29, _, hsp', _⟩
    rw [hrbK6] at h1 h19 h20 h21 h22 h23 h24 h25 h26 h27 h29 hsp'
    exact ⟨hsp', h1.trans hx1, h19.trans hx19, h20.trans hx20, h21.trans hx21, h22.trans hx22, h23.trans hx23, h24.trans hx24, h25.trans hx25, h26.trans hx26, h27.trans hx27, h29.trans hx29⟩
  rcases hpsA6 with ⟨hspA6, hx1A6, hx19A6, hx20A6, hx21A6, hx22A6, hx23A6, hx24A6, hx25A6, hx26A6, hx27A6, hx29A6⟩
  rcases hvA6 with ⟨u6_0, u6_1, u6_2, u6_3, u6_4, u6_5, u6_6, u6_7, u6_8, u6_9, u6_10, u6_11, u6_12, u6_13, u6_14, u6_15, u6_16, u6_17, u6_18, u6_19, u6_20, u6_21, u6_22, u6_23⟩
  rcases rbA6 with ⟨ax0, ax1, ax2, ax3, ax4, ax5, ax6, ax7, ax8, ax9, ax10, ax11, ax12, ax13, ax14, ax15, ax16, ax17, ax18, ax19, ax20, ax21, ax22, ax23, ax24, ax25, ax26, ax27, ax28, ax29, ax30, arsp, apst, afpsr, ⟨av0, av1, av2, av3, av4, av5, av6, av7, av8, av9, av10, av11, av12, av13, av14, av15, av16, av17, av18, av19, av20, av21, av22, av23, av24, av25, av26, av27, av28, av29, av30, av31⟩⟩
  dsimp only at hspA6 hx1A6 hx19A6 hx20A6 hx21A6 hx22A6 hx23A6 hx24A6 hx25A6 hx26A6 hx27A6 hx29A6 u6_0 u6_1 u6_2 u6_3 u6_4 u6_5 u6_6 u6_7 u6_8 u6_9 u6_10 u6_11 u6_12 u6_13 u6_14 u6_15 u6_16 u6_17 u6_18 u6_19 u6_20 u6_21 u6_22 u6_23
  cases hspA6.symm; subst u6_0 u6_1 u6_2 u6_3 u6_4 u6_5 u6_6 u6_7 u6_8 u6_9 u6_10 u6_11 u6_12 u6_13 u6_14 u6_15 u6_16 u6_17 u6_18 u6_19 u6_20 u6_21 u6_22 u6_23
  unfold decK6ExitMem; flat_sp
  refine enter_seg_block 0x66b0 hctx.code (decExtraK6ToK7Atom_sub pl) ?_
  fast_wrap (sym_sample_seg decExtraK6ToK7Atom decExtraK6ToK7Atom_len decExtraK6ToK7Atom_norel decExtraK6ToK7Atom_align hsp16 to 0x14c)
  refine bind_regs_code fun rbK7 hrbK7 => ?_
  exit_seg 0x66b0 0x14c
  fast_prep_sp16 sp [0x890, 0x8c0, 0x8d0, 0x920, 0x930, 0x9c0, 0x9d0] [0x880, 0x940, 0x950, 0x960, 0x970, 0x990]
  refine step_keccak_block 0x67fc hctx.code hctx.keccakRc (decK7Atom_sub pl) rfl (by decide) fun plSub7 hplSub7 hrcSub7 => ?_
  refine decK7_ok hsp16 hsp9e0 p23_0 p23_1 (by rw [hrbK7]) (by rw [hrbK7, hrcSub7]; exact hx19A6) (by rw [hrbK7])
    (by rw [hrbK7]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    fun rbA7 hk7 _ hvA7 => ?_
  refine exit_keccak_block 0x67fc 0x33c hplSub7 ?_
  rcases hk7 with ⟨_, h1_7, _, _, _, _, _, _, h8_7, h9_7, _, _, _, _, _, _, _, h19_7, h20_7, h21_7, h22_7, h23_7, h24_7, h25_7, h26_7, h27_7, _, h29_7, _, hsp_7, _⟩
  rw [hrbK7] at h1_7 h8_7 h9_7 h19_7 h20_7 h21_7 h22_7 h23_7 h24_7 h25_7 h26_7 h27_7 h29_7 hsp_7
  have hpsA7 : DecPostSqueezeRegs pl sp fp i rbA7 :=
    ⟨hsp_7, h1_7.trans hx1A6, h19_7.trans hx19A6, h20_7.trans hx20A6, h21_7.trans hx21A6, h22_7.trans hx22A6, h23_7.trans hx23A6, h24_7.trans hx24A6, h25_7.trans hx25A6, h26_7.trans hx26A6, h27_7.trans hx27A6, h29_7.trans hx29A6⟩
  rcases hpsA7 with ⟨hspA7, hx1A7, hx19A7, hx20A7, hx21A7, hx22A7, hx23A7, hx24A7, hx25A7, hx26A7, hx27A7, hx29A7⟩
  rcases hvA7 with ⟨u7_0, u7_1, u7_2, u7_3, u7_4, u7_5, u7_6, u7_7, u7_8, u7_9, u7_10, u7_11, u7_12, u7_13, u7_14, u7_15, u7_16, u7_17⟩
  rcases rbA7 with ⟨bx0, bx1, bx2, bx3, bx4, bx5, bx6, bx7, bx8, bx9, bx10, bx11, bx12, bx13, bx14, bx15, bx16, bx17, bx18, bx19, bx20, bx21, bx22, bx23, bx24, bx25, bx26, bx27, bx28, bx29, bx30, brsp, bpst, bfpsr, ⟨bv0, bv1, bv2, bv3, bv4, bv5, bv6, bv7, bv8, bv9, bv10, bv11, bv12, bv13, bv14, bv15, bv16, bv17, bv18, bv19, bv20, bv21, bv22, bv23, bv24, bv25, bv26, bv27, bv28, bv29, bv30, bv31⟩⟩
  dsimp only at hspA7 hx1A7 hx19A7 hx20A7 hx21A7 hx22A7 hx23A7 hx24A7 hx25A7 hx26A7 hx27A7 hx29A7 h8_7 h9_7 u7_0 u7_1 u7_2 u7_3 u7_4 u7_5 u7_6 u7_7 u7_8 u7_9 u7_10 u7_11 u7_12 u7_13 u7_14 u7_15 u7_16 u7_17
  cases hspA7.symm; subst h8_7 h9_7 hx20A7 hx26A7 u7_0 u7_1 u7_2 u7_3 u7_4 u7_5 u7_6 u7_7 u7_8 u7_9 u7_10 u7_11 u7_12 u7_13 u7_14 u7_15 u7_16 u7_17
  have hu84 : ptsToUninit (sp + 0x6f50#64) 672 = KyberSampleStep0.uninit8Range sp 0x6f50 84 :=
    ptsToUninit_eq_uninit8Range (sp := sp) 0x6f50 84 (by decide)
  simp only [KyberSampleStep0.uninit8Range, Nat.reduceAdd] at hu84
  unfold decK7ExitMem KyberSampleKeccakDec.decK7Mem; flat_sp; pull_sp sp [0x6f50]; rw [hu84]; clear hu84; flat_sp
  refine enter_seg_block 0x6b38 hctx.code (decExtraSqueeze1Atom_sub pl) ?_
  fast_wrap (sym_sample_seg_safe decExtraSqueeze1Atom decExtraSqueeze1Atom_len decExtraSqueeze1Atom_norel decExtraSqueeze1Atom_align hsp16 to 0x1a8)
  refine bind_regs_code fun rbSqz hrbSqz => ?_
  exit_seg 0x6b38 0x1a8; flat_sp
  simp only [lane64_simdZip1_2d, lane64_simdZip2_2d, lane64_dualLane,
    KyberSampleDecaps1a.lane64_zext64_fin0, Fin.val_zero, Fin.val_one, Nat.reduceEqDiff, ↓reduceIte]
  fast_pull_sp8_group sp 0x6f50 21; change Reaches _ _ (ctx ∗ (regsOwn rbSqz ∗ (rate21LanesAt sp 0x6f50 (keccakF1600 p01_0) ∗ _))) _
  rw [fold_rate21LanesAt, hb0_succ.2]; fast_pull_sp8_group sp 0x6ff8 21
  change Reaches _ _ (ctx ∗ (regsOwn rbSqz ∗ (rate21LanesAt sp 0x6ff8 (keccakF1600 p01_1) ∗ _))) _
  rw [fold_rate21LanesAt, hb1_succ.2]; fast_pull_sp8_group sp 0x70a0 21
  change Reaches _ _ (ctx ∗ (regsOwn rbSqz ∗ (rate21LanesAt sp 0x70a0 (keccakF1600 p23_0) ∗ _))) _
  rw [fold_rate21LanesAt, hb2_succ.2]; fast_pull_sp8_group sp 0x7148 21
  change Reaches _ _ (ctx ∗ (regsOwn rbSqz ∗ (rate21LanesAt sp 0x7148 (keccakF1600 p23_1) ∗ _))) _
  rw [fold_rate21LanesAt, hb3_succ.2]
  have hpsSqz : DecPostSqueezeRegs pl sp fp i rbSqz := by
    rw [hrbSqz]; exact ⟨rfl, hx1A7, hx19A7, rfl, hx21A7, hx22A7, hx23A7, hx24A7, hx25A7, rfl, hx27A7, hx29A7⟩
  rw [cnts4_6750_eq sp d0 d1 d2 d3, slots4_10c0_eq sp h0 h1 h2 h3]
  fast_pull_sp_group sp [0x10c0, 0x12e0, 0x1500, 0x1720]; rw [← slots4_10c0_eq sp h0 h1 h2 h3]
  fast_pull_sp_group sp [0x6f50, 0x6ff8, 0x70a0, 0x7148]; rw [KyberSampleDecaps2a.fold_sqz4_168]
  fast_pull_sp_group sp [0x6750, 0x6758, 0x6760, 0x6768]; rw [← cnts4_6750_eq sp d0 d1 d2 d3]
  refine enter_wrap_block 0x6ce0 hctx.code (rejWrapDec2Atom_sub pl) ?_
  refine rejWrap_dec2_ok (sp_off_no_wrap hspBnd (by decide)) (sp_off_no_wrap hspBnd (by decide))
    (shake128BlockAt_length _ _) (shake128BlockAt_length _ _) (shake128BlockAt_length _ _) (shake128BlockAt_length _ _)
    hinv.1.1 hinv.2.1.1 hinv.2.2.1.1 hinv.2.2.2.1
    (by rw [hrbSqz]) (by rw [hrbSqz]; exact hx23A7) (by rw [hrbSqz]; exact hx24A7)
    (by rw [hrbSqz]; exact hx22A7) (by rw [hrbSqz]; exact hx27A7) fun rbW hkW hr0 hr1 hr2 hr3 => ?_
  refine exit_wrap_block 0x6ce0 0x334 ?_
  refine KyberSampleDecaps2a.bupd_sqz4_168_to_uninit
    (shake128BlockAt_length _ _) (shake128BlockAt_length _ _) (shake128BlockAt_length _ _) (shake128BlockAt_length _ _) ?_
  have hpsW : DecPostSqueezeRegs pl sp fp i rbW := hpsSqz.of_wrapKeep hkW
  have hsimdW : rbW.simd = rbSqz.simd := hkW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [cnts4_6750_eq sp]
  fast_prep_sp16_flat sp [] [0x4e0, 0x750, 0x7d0, 0x7e0, 0x800, 0x830, 0x850, 0x990]
  fast_pull_sp_group sp [0x4b0, 0x4c0, 0x4d0, 0x4f0, 0x500, 0x510, 0x530, 0x710, 0x760, 0x780, 0x790, 0x870, 0x8b0, 0x8f0, 0x900, 0x910, 0x980, 0x9b0, 0x9e0, 0x9f0]
  change Reaches _ _ (ctx ∗ (regsOwn rbW ∗ (clamp2ReadDec sp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∗ _))) _
  fast_pull_sp_group sp [0x4e0, 0x750, 0x7d0, 0x7e0, 0x800, 0x830, 0x850, 0x990]
  change Reaches _ _ (ctx ∗ (regsOwn rbW ∗ (clamp2WriteUninitDec sp ∗ _))) _
  fast_pull_sp_group sp [0x6750, 0x6758, 0x6760, 0x6768]; rw [← cnts4_6750_eq sp]
  refine enter_clamp2_block 0x7014 hctx.code (rejClampDec2Atom_sub pl) ?_
  refine rejClampDec2_ok hsp16 hr0 hr1 hr2 hr3 hpsW.1 hpsW.2.2.2.2.2.2.2.2.1
    (fun _ _ _ hc0 hc1 hc2 hc3 => ?_) (fun rbM hkM hsimdM _ _ _ _ _ => ?_)
  · rw [show extra + 2 + 1 = extra + 3 from rfl, ← parseRej12Candidates_shake128FirstBlocks_succ,
        show extra + 3 + 1 = (extra + 1) + 3 by omega] at hc0 hc1 hc2 hc3
    exact False.elim (rowClampedInv_not_all256 hdiv hrho (extra := extra + 1) ⟨hc0, hc1, hc2, hc3⟩)
  · refine exit_clamp2_more_block 0x7014 0xce8 (by decide) ?_
    have hp0_eq : keccakF1600 p01_0 = keccakPermuteN ((extra + 1) + 2) s0_0 := by
      rw [show (extra + 1) + 2 = extra + 2 + 1 by omega, hs0]; exact hb0_succ.1
    have hp1_eq : keccakF1600 p01_1 = keccakPermuteN ((extra + 1) + 2) s1_0 := by
      rw [show (extra + 1) + 2 = extra + 2 + 1 by omega, hs1]; exact hb1_succ.1
    have hp2_eq : keccakF1600 p23_0 = keccakPermuteN ((extra + 1) + 2) s2_0 := by
      rw [show (extra + 1) + 2 = extra + 2 + 1 by omega, hs2]; exact hb2_succ.1
    have hp3_eq : keccakF1600 p23_1 = keccakPermuteN ((extra + 1) + 2) s3_0 := by
      rw [show (extra + 1) + 2 = extra + 2 + 1 by omega, hs3]; exact hb3_succ.1
    have hvM : decExtraHdrVState rbM (keccakPermuteN ((extra + 1) + 2) s0_0) (keccakPermuteN ((extra + 1) + 2) s1_0)
        (keccakPermuteN ((extra + 1) + 2) s2_0) (keccakPermuteN ((extra + 1) + 2) s3_0) := by
      rw [← hp0_eq, ← hp1_eq, ← hp2_eq, ← hp3_eq]; unfold decExtraHdrVState
      rw [hsimdM, hsimdW, hrbSqz]; dsimp +zetaDelta only [KyberSampleClamp.clamp2Simd]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    unfold clamp2WrittenDec clamp2ReadDec; rw [hsimdW, hrbSqz]; dsimp only
    rw [hp0_eq, hp1_eq, hp2_eq, hp3_eq]
    fast_prep_sp16 sp [0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x4f0, 0x500, 0x510, 0x530, 0x710, 0x720, 0x730, 0x750, 0x760, 0x770, 0x780, 0x790, 0x7a0, 0x7d0, 0x7e0, 0x7f0, 0x800, 0x830, 0x850, 0x870, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8d0, 0x8e0, 0x8f0, 0x900, 0x910, 0x920, 0x930, 0x980, 0x990, 0x9a0, 0x9b0, 0x9c0, 0x9d0, 0x9e0, 0x9f0] [0x110, 0x120, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x460, 0x470, 0x480, 0x490, 0x4a0, 0x520, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x680, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x740, 0x7b0, 0x7c0, 0x810, 0x880, 0x940, 0x950, 0x960, 0x970]
    change Reaches (fun _ => False) (pl.atomAddr kyberDecapsNeonAtom.id + 0x632c#64) (ctx ∗ (regsOwn rbM ∗
      (decExtraHdrSpills sp (keccakPermuteN ((extra + 1) + 2) s0_0) (keccakPermuteN ((extra + 1) + 2) s1_0)
        (keccakPermuteN ((extra + 1) + 2) s2_0) (keccakPermuteN ((extra + 1) + 2) s3_0) ∗ _))) _
    refine Reaches.mono_pre ?_
      (Reaches.refl_post (fun _ => False) (pl.atomAddr kyberDecapsNeonAtom.id + 0x632c#64)
        (fun pc => ⌜pc = pl.atomAddr kyberDecapsNeonAtom.id + 0x632c#64⌝ ∗ DecLoopInv pl ctx sp fp rho i (extra + 1)))
    have hvM' : decExtraHdrVState rbM (rowPerm rho i (extra + 1) 0) (rowPerm rho i (extra + 1) 1)
        (rowPerm rho i (extra + 1) 2) (rowPerm rho i (extra + 1) 3) := by
      unfold rowPerm; rw [← hs0, ← hs1, ← hs2, ← hs3]; exact hvM
    rw [hs0, hs1, hs2, hs3]
    exact pure_sepConj_intro_left rfl (decLoopInv_intro hsp16 hspBnd (hpsW.of_clampKeep hkM) hvM'
      ⟨rej_extra1_clamped i 0 extra hinv.1 rfl, rej_extra1_clamped i 1 extra hinv.2.1 rfl,
       rej_extra1_clamped i 2 extra hinv.2.2.1 rfl, rej_extra1_clamped i 3 extra hinv.2.2.2 rfl⟩
      (by unfold rowPerm; sep_perm))

end DecLoop

end LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyberAux
