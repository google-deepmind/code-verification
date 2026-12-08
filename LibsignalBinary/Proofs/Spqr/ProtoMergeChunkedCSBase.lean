/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit -- proof-setup: allow-public-import
import ProofLib.IPM
import ProofLib.VDec.V2
import LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs

/-!
# Shared `chunked::*` `message::merge` Helpers (`ProtoMergeChunkedCSBase`)

Shared `.rodata.cst16` 16-byte niche constant, `SpqrByteVecOwn` / `SpqrNestedByteVecOwn`
open/close, `Option` niche-init / cap-open V2 helpers, pure BitVec / WireType lemmas,
and inner-loop budget helpers for `pqrpb::v1_state::chunked::*` merge proofs in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSBase

open Arm64
open AtomSep (SepProp Dfrac Entails emp pure_sepConj_intro_left pure_sepConj_elim_left
  sepConj_assoc sepConj_comm sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim
  ptsTo ptsTo_append ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_uninit_of_full
  length_leBytes64 length_leBytes128)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom RODataAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder PolynomialDecoder ProtoAuthenticator
  pbToProtoPolyEncoder pbToProtoPolyDecoder)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr decodeVarint decodeKey mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (ProtoPrefixStep mergeLoopBin mergeMessageBin)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn SpqrByteVecSliceOwn
  SpqrNestedByteVecOwn ProtoPolyEncoderOwn ProtoPolyDecoderOwn ProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (PolynomialEncoderPBOwn PolynomialDecoderPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (roData_ptsTo_full mergePhysNeed
  prostErrStepPhys prostErrStepSlots)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (LoopBudget loopBudget_step_err)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs (
  add_bnd_v2 ptsToU64_to_raw raw_to_ptsToU64 raw_to_ptsToU32 uninit_split_at pm_ofNat_eq_of_subPState)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode MaybeZeroCapByteVecOwn
  AuthFlexOwn PolyEncFlexOwn PolyDecFlexOwn)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit (
  maybeExactNestedByteVec_of_empty_hdr authFlexOwn_default_of_stps)

/-! ## 1. `.rodata.cst16` Niche Constant & Sub-Message Error Budget -/

@[expose] def cst16NicheBytes : List (BitVec 8) :=
  leBytes64 0#64 ++ leBytes64 vecNoneNicheWord

theorem leBytes128_cst16NicheBytes :
    leBytes128 (word128OfBytesLE cst16NicheBytes 0) = cst16NicheBytes := by
  dsimp only [cst16NicheBytes]
  rw [← AtomSep.Pure.leBytes128_append vecNoneNicheWord 0#64, AtomSep.word128OfBytesLE_leBytes128]

theorem sub_msg_err_rem {M SubM : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {subMf : SubM → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (SubM × List (BitVec 8))}
    {C E k k_sub pa curPhys pa' limit depth depth' : Nat}
    {m0 curM : M} {subInit : SubM} {bs0 cur rest : List (BitVec 8)}
    {tag : BitVec 32} {wt_f : WireType} {esub : DecodeErr}
    (hk : k_sub < k) (hgt : limit < cur.length)
    (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hsub : mergeMessage subMf wt_f subInit rest depth' = .error esub)
    (herr_f : mf curM tag wt_f rest depth' = .error esub)
    (hpa_sub : curPhys - mergePhysNeed subMf C E k_sub wt_f subInit rest depth' ≤ pa')
    (hb : LoopBudget mf C E k pa m0 bs0 depth curM cur limit depth' curPhys) :
    E ≤ pa' ∧ pa - mergePhysNeed mf C E k .lengthDelimited m0 bs0 depth ≤ pa' - E := by
  have hstep := loopBudget_step_err hgt hdk herr_f hb
  unfold mergePhysNeed at hpa_sub; rw [hsub] at hpa_sub; dsimp only at hpa_sub
  have hke : (k_sub + 1) * E + E ≤ (k + 1) * E := by
    have := Nat.mul_le_mul_right E (show k_sub + 2 ≤ k + 1 by omega)
    rw [Nat.succ_mul] at this; exact this
  exact ⟨by omega, by omega⟩

/-! ## 2. `SpqrByteVecOwn` / `SpqrNestedByteVecOwn` Open/Close -/

@[expose] def SpqrByteVecCapRest (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64)
    (bs : List (BitVec 8)) (cap : Nat) (bufPtr : BitVec 64) : SepProp :=
  ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
  ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
  ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
  (if cap = 0 then emp
   else ptsTo bufPtr .full bs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap)

theorem spqrByteVecOwn_open (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64)
    (bs : List (BitVec 8)) :
    SpqrByteVecOwn block hdrPtr .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
        SpqrByteVecCapRest block hdrPtr bs cap bufPtr := by
  unfold SpqrByteVecOwn SpqrByteVecCapRest
  refine sepExists_elim fun cap => sepExists_elim fun bufPtr => ?_
  refine pure_sepConj_elim_left fun ⟨hb, hlen, hcap, hne, hbuf⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [↓reduceIte]
  refine pure_sepConj_intro_left hcap ?_
  have hp : hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64 :=
    ⟨hb, hlen, hne, hbuf⟩
  sep_frame

theorem spqrByteVecOwn_close (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64)
    (bs : List (BitVec 8)) (cap : Nat) (bufPtr : BitVec 64) (hcap : cap < 2 ^ 63) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ SpqrByteVecCapRest block hdrPtr bs cap bufPtr) ⊢
      SpqrByteVecOwn block hdrPtr .full bs := by
  rw [sepConj_comm]; unfold SpqrByteVecCapRest SpqrByteVecOwn; simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hb, hlen, hne, hbuf⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [↓reduceIte]
  exact pure_sepConj_intro_left ⟨hb, hlen, hcap, hne, hbuf⟩ (by sep_perm)

@[expose] def SpqrNestedByteVecCapRest (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64)
    (vecs : List (List (BitVec 8))) (cap : Nat) (bufPtr : BitVec 64) : SepProp :=
  ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ vecs.length ≤ cap ∧ cap * 24 < 2 ^ 63 ∧
    bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 24 ≤ 2 ^ 64⌝ ∗
  ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
  ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 vecs.length) ∗
  (if cap = 0 then emp
   else SpqrByteVecSliceOwn block bufPtr .full vecs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((cap - vecs.length) * 24) ∗
     block bufPtr (cap * 24))

theorem spqrNestedByteVecOwn_open (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64)
    (vecs : List (List (BitVec 8))) :
    SpqrNestedByteVecOwn block hdrPtr .full vecs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
        SpqrNestedByteVecCapRest block hdrPtr vecs cap bufPtr := by
  unfold SpqrNestedByteVecOwn SpqrNestedByteVecCapRest
  refine sepExists_elim fun cap => sepExists_elim fun bufPtr => ?_
  refine pure_sepConj_elim_left fun ⟨hb, hlen, hcap24, hne, hal, hbuf⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [↓reduceIte]
  refine pure_sepConj_intro_left (by omega : cap < 2 ^ 63) ?_
  have hp : hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ vecs.length ≤ cap ∧ cap * 24 < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 24 ≤ 2 ^ 64 :=
    ⟨hb, hlen, hcap24, hne, hal, hbuf⟩
  sep_frame

theorem spqrNestedByteVecOwn_close (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64)
    (vecs : List (List (BitVec 8))) (cap : Nat) (bufPtr : BitVec 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
      SpqrNestedByteVecCapRest block hdrPtr vecs cap bufPtr) ⊢
      SpqrNestedByteVecOwn block hdrPtr .full vecs := by
  rw [sepConj_comm]; unfold SpqrNestedByteVecCapRest SpqrNestedByteVecOwn; simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hb, hlen, hcap24, hne, hal, hbuf⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [↓reduceIte]
  exact pure_sepConj_intro_left ⟨hb, hlen, hcap24, hne, hal, hbuf⟩ (by sep_perm)

/-! ## 3. Shared V2 `.rodata.cst16`, Pure BitVec/WireType, Niche-Init, & Budget Helpers -/

abbrev cst16Word : BitVec 128 := word128OfBytesLE cst16NicheBytes 0

theorem ro_cst16_ptsTo (atom : ObjDataAtom) (pl : LinkPlacement)
    (hbytes : atom.bytes = cst16NicheBytes := by decide)
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide) :
    RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id + 0#64) .discarded (leBytes128 cst16Word) := by
  have hr := roData_ptsTo_full (atom := atom) (pl := pl) hnorel hlen
  rw [hbytes, ← leBytes128_cst16NicheBytes] at hr
  rwa [BitVec.add_zero]

theorem ptsTo_16_to_uninit (p : BitVec 64) (w : BitVec 128) :
    ptsTo p .full (leBytes128 w) ⊢ |==> ptsToUninit p 16 := by
  simpa [length_leBytes128] using ptsTo_uninit_of_full p (leBytes128 w)

theorem bv64_add_nat_add (p : BitVec 64) (a b : Nat) :
    (p + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem add_flags_niche_eq (cap : Nat) (hcap : cap < 2 ^ 63) :
    ConditionHolds .NE (AtomSep.addPState (BitVec.ofNat 64 cap) 1#64) = true := by
  simp only [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry,
    Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', beq_eq_false_iff_ne]
  intro h0; have hto := congrArg BitVec.toNat h0
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega

theorem pm_wt_tr32_tr8 (w : BitVec 64) {wt : WireType}
    (h : wt.toU32.truncate 8 = w.truncate 8) :
    (BitVec.zeroExtend 64 (w.truncate 32)).truncate 8 = wt.toU32.truncate 8 := by
  rw [h]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi, Nat.lt_trans hi (by decide : 8 < 64)]

theorem dv_ok_or_lin_of_canon {mode : BudgetMode} {r : List (BitVec 8)}
    (h : mode = .canon → (decodeVarint r).isOk = true) :
    mode = .linear ∨ ∃ v r', decodeVarint r = .ok (v, r') := by
  cases mode with
  | linear => exact Or.inl rfl
  | canon =>
    have hok := h rfl
    rcases hdv : decodeVarint r with _ | ⟨v, r'⟩
    · simp [hdv, Except.isOk, Except.toBool] at hok
    · exact Or.inr ⟨v, r', rfl⟩

theorem pm_wt_ne2_of_sub64 (w : BitVec 64) {wt : WireType}
    (htr : wt.toU32.truncate 8 = w.truncate 8) (hlt : w.toNat < 6)
    (hne : ConditionHolds .NE (AtomSep.subPState w 2#64) = true) : wt ≠ .lengthDelimited := by
  intro heq; subst heq
  have hw2 : w = 2#64 := by
    have ht : w.truncate 8 = 2#8 := htr.symm
    apply BitVec.eq_of_toNat_eq; have h1 := congrArg BitVec.toNat ht
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1; change w.toNat = 2; omega
  subst hw2; simp [ConditionHolds, AtomSep.subPState, AtomSep.AddWithCarry] at hne

theorem pm_wt_eq2_of_sub64 (w : BitVec 64) {wt : WireType}
    (htr : wt.toU32.truncate 8 = w.truncate 8)
    (hne : ConditionHolds .NE (AtomSep.subPState w 2#64) = false) : wt = .lengthDelimited := by
  have hw2 : w = 2#64 := BitVec.eq_of_toNat_eq (pm_ofNat_eq_of_subPState w.isLt (by decide : 2 < 2 ^ 64) (by simpa using hne))
  subst hw2; cases wt <;> simp_all [WireType.toU32]

theorem pm_wt_ne0_of_nz64 (w : BitVec 64) {wt : WireType}
    (htr : wt.toU32.truncate 8 = w.truncate 8) (hlt : w.toNat < 6) (hnz : (w != 0#64) = true) : wt ≠ .varint := by
  intro heq; subst heq
  have hw0 : w = 0#64 := by
    have ht : w.truncate 8 = 0#8 := htr.symm
    apply BitVec.eq_of_toNat_eq; have h1 := congrArg BitVec.toNat ht
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1; change w.toNat = 0; omega
  subst hw0; simp at hnz

theorem pm_wt_eq0_of_zr64 (w : BitVec 64) {wt : WireType}
    (htr : wt.toU32.truncate 8 = w.truncate 8) (hzr : (w != 0#64) = false) : wt = .varint := by
  have hw0 : w = 0#64 := bne_eq_false_iff_eq.mp hzr
  subst hw0; cases wt <;> simp_all [WireType.toU32]

theorem pm_lt_of_sub_cc {n : Nat} {m : BitVec 64} (hn : n < 2 ^ 64)
    (hcc : ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 n) m) = true) : n < m.toNat := by
  have h : BitVec.ofNat 64 n < m := by simpa using hcc
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at h; exact h

theorem pm_le_of_not_cc {n : Nat} {m : BitVec 64} (hn : n < 2 ^ 64)
    (hcc : ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 n) m) = false) : m.toNat ≤ n := by
  have h : m ≤ BitVec.ofNat 64 n := by simpa using hcc
  rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at h; exact h

theorem pm_tr32_zext64_lsr3 (k : BitVec 64) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 k) >>> 3) = k.truncate 32 >>> 3 := by
  bv_omega

theorem pm_tag_ne_of_le2 {t : BitVec 32} (h : ConditionHolds .LE (AtomSep.subPState t 2#32) = true) :
    t ≠ 3#32 ∧ t ≠ 4#32 ∧ t ≠ 5#32 :=
  ⟨fun heq => by subst heq; exact absurd h (by decide),
   fun heq => by subst heq; exact absurd h (by decide),
   fun heq => by subst heq; exact absurd h (by decide)⟩

theorem pm_tag_ne_of_gt2 {t : BitVec 32} (h : ConditionHolds .LE (AtomSep.subPState t 2#32) = false) :
    t ≠ 1#32 ∧ t ≠ 2#32 :=
  ⟨fun heq => by subst heq; exact absurd h (by decide),
   fun heq => by subst heq; exact absurd h (by decide)⟩

theorem pm_tag_ne_of_gt2_gt {t : BitVec 32} (h : ConditionHolds .GT (AtomSep.subPState t 2#32) = true) :
    t ≠ 1#32 ∧ t ≠ 2#32 :=
  ⟨fun heq => by subst heq; exact absurd h (by decide),
   fun heq => by subst heq; exact absurd h (by decide)⟩

theorem pm_tag_ne_of_le2_gt {t : BitVec 32} (h : ConditionHolds .GT (AtomSep.subPState t 2#32) = false) :
    t ≠ 3#32 ∧ t ≠ 4#32 :=
  ⟨fun heq => by subst heq; exact absurd h (by decide),
   fun heq => by subst heq; exact absurd h (by decide)⟩

theorem join_pair64_at {p q : BitVec 64} (hq : p + 8#64 = q) (v1 v2 : BitVec 64) :
    (ptsTo p .full (leBytes64 v1) ∗ ptsTo q .full (leBytes64 v2)) ⊢
      ptsTo p .full (leBytes64 v1 ++ leBytes64 v2) := by
  subst hq
  have h := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 v1) (bs2 := leBytes64 v2)
    (by rw [length_leBytes64, length_leBytes64]; decide)).symm
  rw [length_leBytes64] at h; exact Entails.of_eq h

theorem uninit_48_for_storePair (p : BitVec 64) :
    ptsToUninit p 48 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 32) :=
  uninit_split_at p 16 32 (by decide)

theorem niche_prefix_to_uninit_v2 (ptr : BitVec 64) (tail : List (BitVec 8))
    (k tailLen : Nat) (htail : tail.length = tailLen) (hk : k ≤ tailLen) (hok : 8 + tailLen ≤ 2 ^ 64) :
    (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail) ⊢
      |==> (ptsToUninit ptr (8 + k) ∗ ptsTo (ptr + BitVec.ofNat 64 (8 + k)) .full (tail.drop k)) := by
  have htk_len : (tail.take k).length = k := by simp [htail, hk]
  have hdr_len : (tail.drop k).length = tailLen - k := by simp [htail]
  have hsplit := ptsTo_append (addr := ptr + 8#64) (dq := .full)
    (bs1 := tail.take k) (bs2 := tail.drop k) (by rw [htk_len, hdr_len]; omega)
  rw [List.take_append_drop, htk_len, bv64_add_nat_add] at hsplit
  have hjoin := (ptsTo_append (addr := ptr) (dq := .full)
    (bs1 := leBytes64 vecNoneNicheWord) (bs2 := tail.take k) (by rw [length_leBytes64, htk_len]; omega)).symm
  rw [length_leBytes64] at hjoin
  have hu := ptsTo_uninit_of_full ptr (leBytes64 vecNoneNicheWord ++ tail.take k)
  rw [List.length_append, length_leBytes64, htk_len] at hu
  iStart as [h0 ht]
  iDestruct (Entails.of_eq hsplit) with [ht] as [htk hdr]
  iDestruct (Entails.of_eq hjoin) with [h0 htk] as hpre
  iMod (hu) with [hpre] as hun; iFrame

theorem optPolyEnc_none_to_uninit_off (base : BitVec 64) (off : Nat)
    (tail : List (BitVec 8)) (htail : tail.length = 48) :
    (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 vecNoneNicheWord) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 8)) .full tail) ⊢
      |==> (ptsToUninit (base + BitVec.ofNat 64 off) 16 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 16)) 16 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 32)) 16 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 48)) 4 ∗
        ptsTo (base + BitVec.ofNat 64 (off + 52)) .full (tail.drop 44)) := by
  have hu := niche_prefix_to_uninit_v2 (base + BitVec.ofNat 64 off) tail 44 48 htail (by decide) (by decide)
  have h52 : ptsToUninit (base + BitVec.ofNat 64 off) 52 =
      (ptsToUninit (base + BitVec.ofNat 64 off) 16 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 16)) 16 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 32)) 16 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 48)) 4) := by
    rw [uninit_split_at _ 48 4 (by decide), uninit_split_at _ 32 16 (by decide),
        uninit_split_at _ 16 16 (by decide)]
    simp only [bv64_add_nat_add, AtomSep.sepConj_assoc]
  rw [bv64_add_nat_add, bv64_add_nat_add, h52] at hu
  iStart as [h0 ht]; iMod (hu) with [h0 ht] as [[u0 [u1 [u2 u3]]] hpad]; iFrame

theorem polyEncFlexOwn_of_v2_stps_off (exact : Bool) (block : BitVec 64 → Nat → SepProp)
    (base : BitVec 64) (off : Nat) (pad4 : List (BitVec 8))
    (hb : (base + BitVec.ofNat 64 off).toNat + 0x38 ≤ 2 ^ 64) (hp : pad4.length = 4) :
    (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 0#64) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 8)) .full (leBytes64 8#64) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 16)) .full (leBytes64 0#64) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 24)) .full (leBytes64 0#64) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 32)) .full (leBytes64 8#64) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 40)) .full (leBytes64 0#64) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 48)) .full (leBytes32 0#32) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 52)) .full pad4) ⊢
      PolyEncFlexOwn exact block (base + BitVec.ofNat 64 off) default := by
  have hv1 := maybeExactNestedByteVec_of_empty_hdr exact block (base + BitVec.ofNat 64 off) 8#64 (by omega) (by decide) (by decide)
  have hv2 := maybeExactNestedByteVec_of_empty_hdr exact block (base + BitVec.ofNat 64 (off + 24)) 8#64
    (by rw [← bv64_add_nat_add]; exact add_bnd_v2 (off := 24) (sz := 24) (by omega)) (by decide) (by decide)
  simp only [bv64_add_nat_add] at hv1 hv2
  iStart as [a0 a1 a2 a3 a4 a5 a6 a7]
  iDestruct (raw_to_ptsToU64 _ 0#64) with [a0] as u0
  iDestruct (raw_to_ptsToU64 _ 8#64) with [a1] as u1
  iDestruct (raw_to_ptsToU64 _ 0#64) with [a2] as u2
  iDestruct (raw_to_ptsToU64 _ 0#64) with [a3] as u3
  iDestruct (raw_to_ptsToU64 _ 8#64) with [a4] as u4
  iDestruct (raw_to_ptsToU64 _ 0#64) with [a5] as u5
  iDestruct (raw_to_ptsToU32 _ 0#32) with [a6] as u6
  iDestruct (hv1) with [u0 u1 u2] as v1
  iDestruct (hv2) with [u3 u4 u5] as v2
  unfold PolyEncFlexOwn; dsimp only [pbToProtoPolyEncoder, default, Inhabited.default]
  simp only [bv64_add_nat_add]
  iExists pad4; iSplit; · exact ⟨hb, hp⟩
  · iFrame

theorem optPolyDec_none_to_uninit_off (base : BitVec 64) (off : Nat)
    (tail : List (BitVec 8)) (htail : tail.length = 32) :
    (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 vecNoneNicheWord) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 8)) .full tail) ⊢
      |==> (ptsToUninit (base + BitVec.ofNat 64 off) 16 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 16)) 16 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 32)) 1 ∗
        ptsTo (base + BitVec.ofNat 64 (off + 33)) .full (tail.drop 25)) := by
  have hu := niche_prefix_to_uninit_v2 (base + BitVec.ofNat 64 off) tail 25 32 htail (by decide) (by decide)
  have h33 : ptsToUninit (base + BitVec.ofNat 64 off) 33 =
      (ptsToUninit (base + BitVec.ofNat 64 off) 16 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 16)) 16 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 32)) 1) := by
    rw [uninit_split_at _ 32 1 (by decide), uninit_split_at _ 16 16 (by decide)]
    simp only [bv64_add_nat_add, AtomSep.sepConj_assoc]
  rw [bv64_add_nat_add, bv64_add_nat_add, h33] at hu
  iStart as [h0 ht]; iMod (hu) with [h0 ht] as [[u0 [u1 u2]] hpad]; iFrame

theorem polyDecFlexOwn_of_v2_stps_off (exact : Bool) (block : BitVec 64 → Nat → SepProp)
    (base : BitVec 64) (off : Nat) (pad7 : List (BitVec 8))
    (hb : (base + BitVec.ofNat 64 off).toNat + 0x28 ≤ 2 ^ 64) (hp : pad7.length = 7) :
    (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 0#64) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 8)) .full (leBytes64 8#64) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 16)) .full (leBytes64 0#64) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 24)) .full (leBytes64 0#64) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 32)) .full [0#8] ∗
     ptsTo (base + BitVec.ofNat 64 (off + 33)) .full pad7) ⊢
      PolyDecFlexOwn exact block (base + BitVec.ofNat 64 off) default := by
  have hv := maybeExactNestedByteVec_of_empty_hdr exact block (base + BitVec.ofNat 64 off) 8#64 (by omega) (by decide) (by decide)
  have h0_64 : leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 := by decide
  have h3 := ptsTo_append (addr := base + BitVec.ofNat 64 (off + 24)) (dq := .full)
    (bs1 := leBytes32 0#32) (bs2 := leBytes32 0#32) (by decide)
  have hlen32 : (leBytes32 0#32).length = 4 := by decide
  rw [hlen32, bv64_add_nat_add] at h3
  simp only [bv64_add_nat_add] at hv
  iStart as [a0 a1 a2 a3 a4 a5]
  iDestruct (raw_to_ptsToU64 _ 0#64) with [a0] as u0
  iDestruct (raw_to_ptsToU64 _ 8#64) with [a1] as u1
  iDestruct (raw_to_ptsToU64 _ 0#64) with [a2] as u2
  iDestruct (hv) with [u0 u1 u2] as v1
  iDestruct (Entails.of_eq (by rw [h0_64, h3])) with [a3] as [w24 w28]
  iDestruct (raw_to_ptsToU32 _ 0#32) with [w24] as u24
  iDestruct (raw_to_ptsToU32 _ 0#32) with [w28] as u28
  unfold PolyDecFlexOwn; dsimp only [pbToProtoPolyDecoder, default, Inhabited.default]
  simp only [bv64_add_nat_add, AtomSep.ptsToU8]
  iExists pad7; iSplit; · exact ⟨hb, hp⟩
  · iFrame

theorem polyEncPBOwn_open_cap (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (e : PolynomialEncoder) :
    PolynomialEncoderPBOwn block p .full e ⊢
      ∃ₛ cap : Nat, ∃ₛ R : SepProp,
        ⌜cap < 2 ^ 63 ∧ ((ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R) ⊢
          PolyEncFlexOwn (BudgetMode.linear == BudgetMode.canon) block p e)⌝ ∗
        ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R := by
  iStart as h; unfold PolynomialEncoderPBOwn ProtoPolyEncoderOwn
  iDestruct h as ⟨%pad, %hp, hpts, hpolys, hidx, hpad⟩
  iDestruct (spqrNestedByteVecOwn_open block p (pbToProtoPolyEncoder e).pts) with [hpts] as ⟨%cap, %bptr, %hcap, hcap_u, hrest⟩
  iDestruct (ptsToU64_to_raw p (BitVec.ofNat 64 cap)) with [hcap_u] as h0
  iExists cap; iExists (SpqrNestedByteVecCapRest block p (pbToProtoPolyEncoder e).pts cap bptr ∗
    SpqrNestedByteVecOwn block (p + 0x18#64) .full (pbToProtoPolyEncoder e).polys ∗
    ptsToU32 (p + 0x30#64) .full (pbToProtoPolyEncoder e).idx ∗ ptsTo (p + 0x34#64) .full pad)
  iSplit
  · exact ⟨hcap, by
      iStart as [hc [hr [hpo [hi hpa]]]]
      iDestruct (raw_to_ptsToU64 p (BitVec.ofNat 64 cap)) with [hc] as hcu
      iDestruct (spqrNestedByteVecOwn_close block p (pbToProtoPolyEncoder e).pts cap bptr) with [hcu hr] as hpts'
      change _ ⊢ PolynomialEncoderPBOwn block p .full e
      unfold PolynomialEncoderPBOwn ProtoPolyEncoderOwn
      iExists pad; iSplit; · exact hp
      · iFrame⟩
  · iFrame

theorem polyDecPBOwn_open_cap (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (d : PolynomialDecoder) :
    PolynomialDecoderPBOwn block p .full d ⊢
      ∃ₛ cap : Nat, ∃ₛ R : SepProp,
        ⌜cap < 2 ^ 63 ∧ ((ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R) ⊢
          PolyDecFlexOwn (BudgetMode.linear == BudgetMode.canon) block p d)⌝ ∗
        ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R := by
  iStart as h; unfold PolynomialDecoderPBOwn ProtoPolyDecoderOwn
  iDestruct h as ⟨%pad, %hp, hpts, hpn, hpo, hic, hpad⟩
  iDestruct (spqrNestedByteVecOwn_open block p (pbToProtoPolyDecoder d).pts) with [hpts] as ⟨%cap, %bptr, %hcap, hcap_u, hrest⟩
  iDestruct (ptsToU64_to_raw p (BitVec.ofNat 64 cap)) with [hcap_u] as h0
  iExists cap; iExists (SpqrNestedByteVecCapRest block p (pbToProtoPolyDecoder d).pts cap bptr ∗
    ptsToU32 (p + 0x18#64) .full (pbToProtoPolyDecoder d).ptsNeeded ∗
    ptsToU32 (p + 0x1c#64) .full (pbToProtoPolyDecoder d).polys ∗
    ptsToU8 (p + 0x20#64) .full (if (pbToProtoPolyDecoder d).isComplete then 1#8 else 0#8) ∗
    ptsTo (p + 0x21#64) .full pad)
  iSplit
  · exact ⟨hcap, by
      iStart as [hc [hr [h1 [h2 [h3 h4]]]]]
      iDestruct (raw_to_ptsToU64 p (BitVec.ofNat 64 cap)) with [hc] as hcu
      iDestruct (spqrNestedByteVecOwn_close block p (pbToProtoPolyDecoder d).pts cap bptr) with [hcu hr] as hpts'
      change _ ⊢ PolynomialDecoderPBOwn block p .full d
      unfold PolynomialDecoderPBOwn ProtoPolyDecoderOwn
      iExists pad; iSplit; · exact hp
      · iFrame⟩
  · iFrame

theorem optAuth_none_to_uninit_off (base : BitVec 64) (off : Nat)
    (tail : List (BitVec 8)) (htail : tail.length = 40) :
    (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 vecNoneNicheWord) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 8)) .full tail) ⊢
      |==> (ptsToUninit (base + BitVec.ofNat 64 off) 16 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 16)) 16 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 32)) 16) := by
  have hu := niche_prefix_to_uninit_v2 (base + BitVec.ofNat 64 off) tail 40 40 htail (by decide) (by decide)
  have h48 : ptsToUninit (base + BitVec.ofNat 64 off) 48 =
      (ptsToUninit (base + BitVec.ofNat 64 off) 16 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 16)) 16 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 32)) 16) := by
    rw [uninit_split_at _ 32 16 (by decide), uninit_split_at _ 16 16 (by decide)]
    simp only [bv64_add_nat_add, AtomSep.sepConj_assoc]
  have hnil : tail.drop 40 = [] := List.drop_eq_nil_of_le (by omega)
  rw [bv64_add_nat_add, h48, hnil] at hu
  iStart as [h0 ht]; iMod (hu) with [h0 ht] as [[u0 [u1 u2]] _hemp]; iFrame

theorem authFlexOwn_of_v2_stps_off (fresh : Bool) (block : BitVec 64 → Nat → SepProp)
    (base : BitVec 64) (off : Nat) (hb : (base + BitVec.ofNat 64 off).toNat + 0x30 ≤ 2 ^ 64) :
    (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 0#64) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 8)) .full (leBytes64 1#64) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 16)) .full (leBytes64 0#64) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 24)) .full (leBytes64 0#64) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 32)) .full (leBytes64 1#64) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 40)) .full (leBytes64 0#64)) ⊢
      AuthFlexOwn (fresh, fresh) block (base + BitVec.ofNat 64 off) default := by
  have hdef := authFlexOwn_default_of_stps fresh block (base + BitVec.ofNat 64 off) hb
  simp only [bv64_add_nat_add] at hdef
  iStart as [a0 a1 a2 a3 a4 a5]
  iDestruct (join_pair64_at (bv64_add_nat_add base off 8) 0#64 1#64) with [a0 a1] as p0
  iDestruct (join_pair64_at (bv64_add_nat_add base (off + 16) 8) 0#64 0#64) with [a2 a3] as p1
  iDestruct (join_pair64_at (bv64_add_nat_add base (off + 32) 8) 1#64 0#64) with [a4 a5] as p2
  iApply (hdef); iFrame

theorem protoAuth_open_cap (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (a : ProtoAuthenticator) :
    ProtoAuthenticatorOwn block p .full a ⊢
      ∃ₛ cap : Nat, ∃ₛ R : SepProp,
        ⌜cap < 2 ^ 63 ∧ ((ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R) ⊢
          AuthFlexOwn (BudgetMode.linear == BudgetMode.canon, BudgetMode.linear == BudgetMode.canon) block p a)⌝ ∗
        ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R := by
  iStart as h; unfold ProtoAuthenticatorOwn; iDestruct h as ⟨%hb, hchain, hkey⟩
  iDestruct (spqrByteVecOwn_open block p a.rootKey) with [hchain] as ⟨%cap, %bptr, %hcap, hcap_u, hrest⟩
  iDestruct (ptsToU64_to_raw p (BitVec.ofNat 64 cap)) with [hcap_u] as h0
  iExists cap; iExists (SpqrByteVecCapRest block p a.rootKey cap bptr ∗ SpqrByteVecOwn block (p + 0x18#64) .full a.macKey)
  iSplit
  · exact ⟨hcap, by
      iStart as [hc [hr hk]]
      iDestruct (raw_to_ptsToU64 p (BitVec.ofNat 64 cap)) with [hc] as hcu
      iDestruct (spqrByteVecOwn_close block p a.rootKey cap bptr hcap) with [hcu hr] as hch
      unfold AuthFlexOwn
      simp only [MaybeZeroCapByteVecOwn,
        show (BudgetMode.linear == BudgetMode.canon) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      iSplit; · exact hb
      · iFrame⟩
  · iFrame

theorem inner_exit_ok_gen {U : Type}
    {uMf : U → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (U × List (BitVec 8))}
    (hpre : ∀ m t wt d, ProtoPrefixStep (uMf m t wt · d))
    {bs rest innerRest0 cur_in : List (BitVec 8)} {innerLen : BitVec 64} {u0 curU : U}
    (hdv_in : decodeVarint rest = .ok (innerLen, innerRest0))
    (hir_le : innerRest0.length ≤ bs.length)
    (hir_sub : innerRest0 = bs.drop (bs.length - innerRest0.length))
    (hcur_sub : cur_in = bs.drop (bs.length - cur_in.length))
    (hlen_in : innerLen.toNat ≤ innerRest0.length)
    (heq_lim : cur_in.length = innerRest0.length - innerLen.toNat)
    (hloop_in : mergeLoopBin uMf (innerRest0.length - (innerRest0.length - innerLen.toNat)) u0 innerRest0
        (innerRest0.length - innerLen.toNat) 97 =
      mergeLoopBin uMf (cur_in.length - (innerRest0.length - innerLen.toNat)) curU cur_in
        (innerRest0.length - innerLen.toNat) 97) :
    mergeMessage uMf .lengthDelimited u0 rest 98 = .ok (curU, cur_in) := by
  have hbin : mergeMessageBin uMf .lengthDelimited u0 rest 97 = some (curU, cur_in) := by
    have hloop_eq : mergeLoopBin uMf (innerRest0.length - (innerRest0.length - innerLen.toNat))
        u0 innerRest0 (innerRest0.length - innerLen.toNat) 97 = some curU := by
      rw [hloop_in, show cur_in.length - (innerRest0.length - innerLen.toNat) = 0 by omega]
      simp [mergeLoopBin, heq_lim]
    have hdrop : innerRest0.drop innerLen.toNat = cur_in := by
      rw [hir_sub, List.drop_drop, hcur_sub]; congr 1; omega
    unfold mergeMessageBin
    simp [hdv_in, Except.toOption, show ¬ (innerRest0.length < innerLen.toNat) by omega, hloop_eq, hdrop]
  exact ProtoMergeStep.mergeMessage_of_bin_some hpre hbin

theorem bytes_step_err_budget {pa sa pa_in sa_in curP curS pa' sa'
    Cp Ep Cs Es Bp Bs restLen irLen curInLen : Nat}
    (hb_p : pa + Cp * restLen + Cp + 4 * Ep ≤ curP)
    (hb_s : sa + Cs * restLen + Cs + 4 * Es ≤ curS)
    (hi_p : curP - Cp * (irLen - curInLen) ≤ pa_in)
    (hi_s : curS - Cs * (irLen - curInLen) ≤ sa_in)
    (hpe_p : pa_in - Bp ≤ pa') (hpe_s : sa_in - Bs ≤ sa')
    (hbp : Bp ≤ Cp) (hbs : Bs ≤ Cs) (hstep_e : 2 * prostErrStepPhys ≤ 4 * Ep)
    (hstep_es : 2 * prostErrStepSlots ≤ 4 * Es)
    (hrest : irLen - curInLen ≤ restLen) :
    2 * prostErrStepPhys ≤ pa' ∧ 2 * prostErrStepSlots ≤ sa' ∧
    pa ≤ pa' - 2 * prostErrStepPhys ∧ sa ≤ sa' - 2 * prostErrStepSlots := by
  have hmP := Nat.mul_le_mul_left Cp hrest
  have hmS := Nat.mul_le_mul_left Cs hrest
  omega

theorem inner_err_budget_from_cur {pa sa pa_in sa_in curP curS
    Cp Ep Cs Es restLen irLen curInLen : Nat}
    (hb_p : pa + Cp * restLen + Cp + 4 * Ep ≤ curP)
    (hb_s : sa + Cs * restLen + Cs + 4 * Es ≤ curS)
    (hi_p : curP - Cp * (irLen - curInLen) ≤ pa_in)
    (hi_s : curS - Cs * (irLen - curInLen) ≤ sa_in)
    (hrest : irLen - curInLen ≤ restLen) :
    2 * Ep ≤ pa_in ∧ pa ≤ pa_in - 2 * Ep ∧ 2 * Es ≤ sa_in ∧ sa ≤ sa_in - 2 * Es := by
  have hmP := Nat.mul_le_mul_left Cp hrest
  have hmS := Nat.mul_le_mul_left Cs hrest
  omega

theorem inner_err3_budget_from_cur {pa sa pa_in sa_in curP curS
    Cp Ep Cs Es restLen irLen curInLen : Nat}
    (hb_p : pa + Cp * restLen + Cp + 4 * Ep ≤ curP)
    (hb_s : sa + Cs * restLen + Cs + 4 * Es ≤ curS)
    (hi_p : curP - Cp * (irLen - curInLen) ≤ pa_in)
    (hi_s : curS - Cs * (irLen - curInLen) ≤ sa_in)
    (hrest : irLen - curInLen ≤ restLen) :
    3 * Ep ≤ pa_in ∧ 3 * Es ≤ sa_in ∧ pa ≤ pa_in - 3 * Ep ∧ sa ≤ sa_in - 3 * Es := by
  have hmP := Nat.mul_le_mul_left Cp hrest
  have hmS := Nat.mul_le_mul_left Cs hrest
  omega

theorem inner_auth_err_budget {pa sa pa_in sa_in curP curS pa' sa'
    Cp Ep Cs Es restLen irLen curInLen restInLen : Nat}
    (hb_p : pa + Cp * restLen + Cp + 4 * Ep ≤ curP)
    (hb_s : sa + Cs * restLen + Cs + 4 * Es ≤ curS)
    (hi_p : curP - Cp * (irLen - curInLen) ≤ pa_in)
    (hi_s : curS - Cs * (irLen - curInLen) ≤ sa_in)
    (hpe_p : pa_in - (Cp * restInLen + 2 * Ep) ≤ pa')
    (hpe_s : sa_in - (Cs * restInLen + 2 * Es) ≤ sa')
    (hstep_p : prostErrStepPhys ≤ Ep) (hstep_s : prostErrStepSlots ≤ Es)
    (hrest : irLen - curInLen + restInLen ≤ restLen) :
    2 * prostErrStepPhys ≤ pa' ∧ 2 * prostErrStepSlots ≤ sa' ∧
    pa ≤ pa' - 2 * prostErrStepPhys ∧ sa ≤ sa' - 2 * prostErrStepSlots := by
  have hmP : Cp * (irLen - curInLen) + Cp * restInLen ≤ Cp * restLen := by
    rw [← Nat.left_distrib]; exact Nat.mul_le_mul_left Cp hrest
  have hmS : Cs * (irLen - curInLen) + Cs * restInLen ≤ Cs * restLen := by
    rw [← Nat.left_distrib]; exact Nat.mul_le_mul_left Cs hrest
  omega

theorem inner_varint_err_budget {pa sa pa_in sa_in curP curS pa' sa'
    Cp Ep Cs Es Vp Vs restLen irLen curInLen : Nat}
    (hb_p : pa + Cp * restLen + Cp + 4 * Ep ≤ curP)
    (hb_s : sa + Cs * restLen + Cs + 4 * Es ≤ curS)
    (hi_p : curP - Cp * (irLen - curInLen) ≤ pa_in)
    (hi_s : curS - Cs * (irLen - curInLen) ≤ sa_in)
    (hpe_p : pa_in - Vp ≤ pa') (hpe_s : sa_in - Vs ≤ sa')
    (hvp : Vp ≤ Cp) (hvs : Vs ≤ Cs)
    (hstep_p : prostErrStepPhys ≤ Ep) (hstep_s : prostErrStepSlots ≤ Es)
    (hrest : irLen - curInLen ≤ restLen) :
    2 * prostErrStepPhys ≤ pa' ∧ 2 * prostErrStepSlots ≤ sa' ∧
    pa ≤ pa' - 2 * prostErrStepPhys ∧ sa ≤ sa' - 2 * prostErrStepSlots := by
  have hmP := Nat.mul_le_mul_left Cp hrest
  have hmS := Nat.mul_le_mul_left Cs hrest
  omega

end LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSBase
