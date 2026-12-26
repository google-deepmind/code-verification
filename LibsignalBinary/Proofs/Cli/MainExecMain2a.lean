/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.MainExecParse5 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.MainExecCommit1

/-!
# `libsignal-cli` `main` Pure Bit Helpers, `RustVecU8Buf` Borrowing, & `CliCallOwn` Packing (`Cli.MainExecMain2a`)

Provides pure bit helpers (`msb_ofNat_false_of_lt` used by `Cli.MainRun1`, `orr_hi32_lo32`,
`ofNat64_eq_zero`, `ofNat_add_one_ne_zero`), `MAX_SEND_PLAINTEXT`, `RustVecU8Buf` slice borrowing
and `CoinsState` persistence (`rustVecU8Buf_leak_persist`), and spatial `CliCallOwn` packing
(`CallHeapAt678`, `pack_callOwn_at_78`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecMain2a

open Arm64 ProofLib
open AtomSep (
  SepProp Entails ptsTo ptsToU64 ptsToUninit
  pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left
  sepExists_elim sepExists_intro bupd_mono
)
open AtomSep.ObjLink (LinkPlacement)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord)
open LibsignalBinary.Proofs.Cli.Coins (CoinsGlobalsOwn CoinsState coinsState_of_install)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn CliCallVal CliCallOwn)
open LibsignalBinary.Proofs.Cli.IoDefs (RustVecU8Buf)
open LibsignalBinary.Proofs.Cli.ParseAlloc (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.MainExecParse5 (
  VecHeapOwn rustVecU8Own_of_vecHeapOwn cliAddressOwn_of_words
)
open LibsignalBinary.Proofs.Cli.MainExecCommit1 (getLsbD_63_false_of_lt)

/-- Relative path bytes `"coins"` (`5` B) read by `main` before `coins::install`. -/
@[expose] def coinsPathBytes : List (BitVec 8) := [0x63#8, 0x6f#8, 0x69#8, 0x6e#8, 0x73#8]

/-- Maximum plaintext length (`1_000_000` B) accepted by `send` in `main`. -/
@[expose] def MAX_SEND_PLAINTEXT : Nat := 1000000

private theorem mask_hi32_bit : ∀ j : Fin 64, (0xffffffff00000000#64).getLsbD j.val = decide (32 ≤ j.val) := by
  decide

theorem orr_hi32_lo32 (v : BitVec 64) :
    (v &&& 0xffffffff00000000#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; have hm := mask_hi32_bit ⟨i, hi⟩
  dsimp only [BitVec.zeroExtend, BitVec.truncate]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, hm]
  by_cases h32 : i < 32
  · have hle : ¬ 32 ≤ i := by omega
    simp [h32, hle]
  · have hle : 32 ≤ i := by omega
    simp [h32, hle]

theorem ofNat64_eq_zero {n : Nat} (hlt : n < 2 ^ 64) (h : BitVec.ofNat 64 n = 0#64) : n = 0 := by
  have htn := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at htn
  exact htn

theorem msb_ofNat_false_of_lt {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n - 0#64).msb = false := by
  rw [BitVec.sub_zero, BitVec.msb_eq_getLsbD_last]; exact getLsbD_63_false_of_lt hn

theorem ofNat_add_one_ne_zero {cap : Nat} (hc : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := by
  intro heq; have htn := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at htn; omega

theorem rustVecU8Buf_len_le_cap {block : BitVec 64 → Nat → SepProp}
    {cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)} :
    RustVecU8Buf block cap ptr bs ⊢ ⌜bs.length ≤ cap⌝ ∗ RustVecU8Buf block cap ptr bs := by
  unfold RustVecU8Buf
  by_cases hc : cap = 0
  · subst hc; simp only [↓reduceIte]
    exact AtomSep.pure_elim fun h =>
      pure_sepConj_intro_left (by simp [h.1]) (AtomSep.pure_intro h)
  · simp only [hc, ↓reduceIte]; apply pure_sepConj_elim_left; intro hp
    exact pure_sepConj_intro_left hp.1 (pure_sepConj_intro_left hp Entails.rfl)

theorem rustVecU8Buf_leak_persist (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    {cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)} (hcap_lt : cap < 2 ^ 63) :
    (CoinsGlobalsOwn pl ptr bs.length ∗ RustVecU8Buf block cap ptr bs) ⊢
      |==> CoinsState pl .discarded ptr bs := by
  unfold RustVecU8Buf
  by_cases hc0 : cap = 0
  · subst hc0; simp only [↓reduceIte]
    rw [AtomSep.sepConj_comm]
    refine pure_sepConj_elim_left fun ⟨hbs, _⟩ => ?_; subst hbs
    have hbnd : ptr.toNat + ([] : List (BitVec 8)).length ≤ 2 ^ 64 := by have := ptr.isLt; simp; omega
    refine Entails.trans ?_ (bupd_mono (coinsState_of_install pl .discarded ptr [] (by decide) hbnd))
    simp [AtomSep.ptsTo_nil, AtomSep.bupd_intro]
  · simp only [hc0, ↓reduceIte]
    refine Entails.trans (Q := ⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + cap ≤ USER_VA_LIMIT ∧ ptr.toNat + cap ≤ 2 ^ 64⌝ ∗
      (CoinsGlobalsOwn pl ptr bs.length ∗
        (ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap)))
      (by sep_perm) (pure_sepConj_elim_left fun ⟨hle, _, _, _, _, hbnd⟩ => ?_)
    refine Entails.trans
      (sepConj_mono Entails.rfl (Entails.trans (sepConj_elim_left _ _) (AtomSep.ptsTo_persist ptr .full bs))) ?_
    exact Entails.trans (AtomSep.bupd_frame_l _ _)
      (bupd_mono (coinsState_of_install pl .discarded ptr bs (by omega) (by omega)))

def RustVecU8BufTail (block : BitVec 64 → Nat → SepProp) (cap : Nat) (ptr : BitVec 64)
    (bs : List (BitVec 8)) : SepProp :=
  if cap = 0 then ⌜bs = [] ∧ ptr ≠ 0#64⌝
  else ⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + cap ≤ USER_VA_LIMIT ∧ ptr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap

theorem rustVecU8Buf_open_ptsTo (block : BitVec 64 → Nat → SepProp) (cap : Nat)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Buf block cap ptr bs ⊢
      ⌜ptr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length ≤ cap⌝ ∗ ptsTo ptr .full bs ∗
      RustVecU8BufTail block cap ptr bs := by
  unfold RustVecU8Buf RustVecU8BufTail; by_cases hc : cap = 0
  · subst hc; simp only [↓reduceIte]; refine AtomSep.pure_elim fun ⟨hbs, hnz⟩ => ?_; subst hbs
    exact pure_sepConj_intro_left ⟨by have := ptr.isLt; simp; omega, Nat.zero_le _⟩
      (by rw [AtomSep.ptsTo_nil, AtomSep.emp_sepConj]; exact AtomSep.pure_intro ⟨rfl, hnz⟩)
  · simp only [hc, ↓reduceIte]; apply pure_sepConj_elim_left; intro ⟨hle, hc63, hnz, hal, hva, hbnd⟩
    refine pure_sepConj_intro_left ⟨by omega, hle⟩ ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hle, hc63, hnz, hal, hva, hbnd⟩ Entails.rfl))
    sep_cancel

theorem rustVecU8Buf_close_ptsTo (block : BitVec 64 → Nat → SepProp) (cap : Nat)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    (ptsTo ptr .full bs ∗ RustVecU8BufTail block cap ptr bs) ⊢ RustVecU8Buf block cap ptr bs := by
  unfold RustVecU8Buf RustVecU8BufTail; by_cases hc : cap = 0
  · subst hc; simp only [↓reduceIte]; rw [AtomSep.sepConj_comm]
    apply pure_sepConj_elim_left; intro ⟨hbs, hnz⟩
    subst hbs; rw [AtomSep.ptsTo_nil]; exact AtomSep.pure_intro ⟨rfl, hnz⟩
  · simp only [hc, ↓reduceIte]; rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc]
    apply pure_sepConj_elim_left; intro hp
    exact pure_sepConj_intro_left hp (by sep_perm)

/-! ## 1. `CallHeapAt678` & `CliCallOwn` Packing -/

/-- Heap-only projection of a parsed `init`/`send`/`recv` command ready to pack into `CliCallOwn`. -/
@[expose] def CallHeapAt678 (block : BitVec 64 → Nat → SepProp)
    (x21 x22 x25 x26 w40 w48 w58 : BitVec 64) (call : CliCallVal) : SepProp :=
  match call with
  | .init peerName peerDev bundleBs =>
    ∃ₛ (nameCap bundleCap : Nat) (namePtr bundlePtr : BitVec 64),
      ⌜w40.truncate 8 = peerDev ∧ nameCap < 2 ^ 63 ∧ bundleCap < 2 ^ 63 ∧ x21 = bundlePtr ∧
        x22 = BitVec.ofNat 64 peerName.length ∧ x25 = BitVec.ofNat 64 nameCap ∧
        x26 = BitVec.ofNat 64 bundleBs.length ∧ w48 = BitVec.ofNat 64 bundleCap ∧ w58 = namePtr⌝ ∗
      VecHeapOwn block nameCap namePtr peerName ∗ VecHeapOwn block bundleCap bundlePtr bundleBs
  | .send peerName peerDev =>
    ∃ₛ (nameCap : Nat) (namePtr : BitVec 64),
      ⌜w48.truncate 8 = peerDev ∧ nameCap < 2 ^ 63 ∧ x22 = namePtr ∧ x25 = 0x8000000000000002#64 ∧
        w40 = BitVec.ofNat 64 peerName.length ∧ w58 = BitVec.ofNat 64 nameCap⌝ ∗
      VecHeapOwn block nameCap namePtr peerName
  | .recv peerName peerDev =>
    ∃ₛ (nameCap : Nat) (namePtr : BitVec 64),
      ⌜w48.truncate 8 = peerDev ∧ nameCap < 2 ^ 63 ∧ x22 = namePtr ∧ x25 = 0x8000000000000003#64 ∧
        w40 = BitVec.ofNat 64 peerName.length ∧ w58 = BitVec.ofNat 64 nameCap⌝ ∗
      VecHeapOwn block nameCap namePtr peerName
  | .keygen _ _ _ => ⌜False⌝

private theorem pack_callOwn_sr (block : BitVec 64 → Nat → SepProp) (spF tagOff : BitVec 64)
    (h56 : (spF + 0x78#64).toNat + 56 ≤ 2 ^ 64)
    {nc : Nat} {np x21 x22 x25 x26 w40 w48 w58 : BitVec 64}
    {peerName : List (BitVec 8)} {peerDev : BitVec 8}
    (htr : w48.truncate 8 = peerDev) (hx22 : x22 = np) (hx25 : x25 = speTagBaseWord + tagOff)
    (hw40 : w40 = BitVec.ofNat 64 peerName.length) (hw58 : w58 = BitVec.ofNat 64 nc) :
    (VecHeapOwn block nc np peerName ∗
      ptsToU64 (spF + 0x78#64) .full x25 ∗ ptsToU64 ((spF + 0x78#64) + 8#64) .full w58 ∗
      ptsToU64 (spF + 0x88#64) .full x22 ∗ ptsToU64 ((spF + 0x88#64) + 8#64) .full w40 ∗
      ptsToU64 (spF + 0x98#64) .full w48 ∗ ptsToU64 ((spF + 0x98#64) + 8#64) .full x21 ∗
      ptsToU64 (spF + 0xa8#64) .full x26) ⊢
    ∃ₛ tail16 : List (BitVec 8),
      ⌜(spF + 0x78#64).toNat + 56 ≤ 2 ^ 64 ∧ tail16.length = 16⌝ ∗
      ptsToU64 (spF + 0x78#64) .full (speTagBaseWord + tagOff) ∗
      CliAddressOwn block ((spF + 0x78#64) + 8#64) .full peerName peerDev ∗
      ptsTo ((spF + 0x78#64) + 40#64) .full tail16 := by
  rw [hx22, hx25, hw40, hw58]
  refine Entails.trans ?_ (sepExists_intro _ (leBytes64 x21 ++ leBytes64 x26))
  refine pure_sepConj_intro_left ⟨h56, rfl⟩ ?_
  have hb8 : spF + 0x88#64 = ((spF + 0x78#64) + 8#64) + 8#64 := by simp only [BitVec.add_assoc]; rfl
  have hb16 : (spF + 0x88#64) + 8#64 = ((spF + 0x78#64) + 8#64) + 16#64 := by simp only [BitVec.add_assoc]; rfl
  have hb24 : spF + 0x98#64 = ((spF + 0x78#64) + 8#64) + 24#64 := by simp only [BitVec.add_assoc]; rfl
  have htail : (ptsToU64 ((spF + 0x98#64) + 8#64) .full x21 ∗ ptsToU64 (spF + 0xa8#64) .full x26) =
      ptsTo ((spF + 0x78#64) + 40#64) .full (leBytes64 x21 ++ leBytes64 x26) := by
    have hp := ptsToU64_pair_eq ((spF + 0x78#64) + 40#64) x21 x26
    rw [show (spF + 0x98#64) + 8#64 = (spF + 0x78#64) + 40#64 by simp only [BitVec.add_assoc]; rfl,
        show spF + 0xa8#64 = ((spF + 0x78#64) + 40#64) + 8#64 by simp only [BitVec.add_assoc]; rfl]; exact hp
  rw [hb16, hb8, hb24]
  refine Entails.trans (Q :=
    ptsToU64 (spF + 0x78#64) .full (speTagBaseWord + tagOff) ∗
    (ptsToU64 ((spF + 0x78#64) + 8#64) .full (BitVec.ofNat 64 nc) ∗
      ptsToU64 (((spF + 0x78#64) + 8#64) + 8#64) .full np ∗
      ptsToU64 (((spF + 0x78#64) + 8#64) + 16#64) .full (BitVec.ofNat 64 peerName.length) ∗
      ptsToU64 (((spF + 0x78#64) + 8#64) + 24#64) .full w48 ∗ VecHeapOwn block nc np peerName) ∗
    (ptsToU64 ((spF + 0x98#64) + 8#64) .full x21 ∗ ptsToU64 (spF + 0xa8#64) .full x26)) (by sep_perm) ?_
  have ha32 : ((spF + 0x78#64) + 8#64).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  rw [htail]; exact sepConj_mono Entails.rfl (sepConj_mono (cliAddressOwn_of_words block ha32 htr) Entails.rfl)

theorem pack_callOwn_at_78 (block : BitVec 64 → Nat → SepProp) (spF : BitVec 64)
    (h56 : (spF + 0x78#64).toNat + 56 ≤ 2 ^ 64)
    (x21 x22 x25 x26 w40 w48 w58 : BitVec 64) (call : CliCallVal) :
    (CallHeapAt678 block x21 x22 x25 x26 w40 w48 w58 call ∗
      ptsToU64 (spF + 0x78#64) .full x25 ∗ ptsToU64 (spF + 0x80#64) .full w58 ∗
      ptsToU64 (spF + 0x88#64) .full x22 ∗ ptsToU64 (spF + 0x90#64) .full w40 ∗
      ptsToU64 (spF + 0x98#64) .full w48 ∗ ptsToU64 (spF + 0xa0#64) .full x21 ∗
      ptsToU64 (spF + 0xa8#64) .full x26) ⊢ CliCallOwn block (spF + 0x78#64) .full call := by
  have ha1 : spF + 0x80#64 = (spF + 0x78#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : spF + 0x90#64 = (spF + 0x88#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : spF + 0xa0#64 = (spF + 0x98#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha1, ha2, ha3]
  cases call with
  | keygen _ _ _ => unfold CallHeapAt678; exact pure_sepConj_elim_left False.elim
  | init peerName peerDev bundleBs =>
    unfold CallHeapAt678 CliCallOwn
    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro nc
    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bc
    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro np
    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bp
    simp only [AtomSep.sepConj_assoc]
    apply pure_sepConj_elim_left; intro ⟨htr, _, _, hx21, hx22, hx25, hx26, hw48, hw58⟩
    rw [hx21, hx22, hx25, hx26, hw48, hw58]
    refine pure_sepConj_intro_left h56 ?_
    rw [show (spF + 0x88#64) + 8#64 = (spF + 0x78#64) + 24#64 by simp only [BitVec.add_assoc]; rfl,
        show spF + 0x88#64 = (spF + 0x78#64) + 16#64 by rw [BitVec.add_assoc]; rfl,
        show spF + 0x98#64 = (spF + 0x78#64) + 32#64 by rw [BitVec.add_assoc]; rfl,
        show (spF + 0x78#64) + 32#64 + 8#64 = ((spF + 0x78#64) + 32#64) + 8#64 from rfl,
        show spF + 0xa8#64 = ((spF + 0x78#64) + 32#64) + 16#64 by simp only [BitVec.add_assoc]; rfl]
    refine Entails.trans (Q :=
      (ptsToU64 (spF + 0x78#64) .full (BitVec.ofNat 64 nc) ∗
        ptsToU64 ((spF + 0x78#64) + 8#64) .full np ∗
        ptsToU64 ((spF + 0x78#64) + 16#64) .full (BitVec.ofNat 64 peerName.length) ∗
        ptsToU64 ((spF + 0x78#64) + 24#64) .full w40 ∗ VecHeapOwn block nc np peerName) ∗
      (ptsToU64 ((spF + 0x78#64) + 32#64) .full (BitVec.ofNat 64 bc) ∗
        ptsToU64 (((spF + 0x78#64) + 32#64) + 8#64) .full bp ∗
        ptsToU64 (((spF + 0x78#64) + 32#64) + 16#64) .full (BitVec.ofNat 64 bundleBs.length) ∗
        VecHeapOwn block bc bp bundleBs)) (by sep_perm) ?_
    have hv24 : ((spF + 0x78#64) + 32#64).toNat + 24 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (32#64 : BitVec 64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    exact sepConj_mono (cliAddressOwn_of_words block (by omega) htr) (rustVecU8Own_of_vecHeapOwn block hv24)
  | send peerName peerDev =>
    unfold CallHeapAt678 CliCallOwn
    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro nc
    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro np
    simp only [AtomSep.sepConj_assoc]
    exact pure_sepConj_elim_left fun ⟨htr, _, hx22, hx25, hw40, hw58⟩ =>
      pack_callOwn_sr block spF 2#64 h56 htr hx22 hx25 hw40 hw58
  | recv peerName peerDev =>
    unfold CallHeapAt678 CliCallOwn
    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro nc
    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro np
    simp only [AtomSep.sepConj_assoc]
    exact pure_sepConj_elim_left fun ⟨htr, _, hx22, hx25, hw40, hw58⟩ =>
      pack_callOwn_sr block spF 3#64 h56 htr hx22 hx25 hw40 hw58

end LibsignalBinary.Proofs.Cli.MainExecMain2a
