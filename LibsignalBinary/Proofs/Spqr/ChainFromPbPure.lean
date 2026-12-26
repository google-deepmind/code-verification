/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs

/-!
# SPQR v1.6.0 `Chain::from_pb` Pure & Header Flattening Lemmas (`ChainFromPbPure`)

Pure validation equivalences (`Direction.fromI32?`, `tst #0xffffffffffffffdf`, `/ 112` modular
inverse `0x6db6db6db6db6db7`, `Chain.linksFromPb`) and right-associated header flattening/repackaging
lemmas for `Chain::from_pb` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainFromPbPure

open Arm64
open AtomSep (
  Dfrac SepProp Entails emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepExists_intro sepExists_elim sepExists_sepConj_left
  sepConj_mono sepConj_mono_left sepConj_comm
  pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append
)
open CryptoVerification.LibsignalSpqrV1 (
  Direction Error ChainParamsPB EpochDirectionPB ChainEpochPB ChainPB
  ChainEpochDirection ChainEpoch Chain
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn ChainEpochDirOwn EpochDirectionPBOwn OptEpochDirectionPBOwn
  ChainEpochOwn ChainEpochPBOwn ChainEpochPBSliceOwn OptChainParamsPBOwn ChainPBOwn
  SpqrErrorBytesMatch SpqrErrorOwn ChainResultOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (add_ofNat_bound addr_add_nat_add)

/-! ## 1. Pure Validation & Arithmetic Lemmas -/

theorem fromPb_of_ge_two (pb : ChainPB) (h : decide (2#32 ≤ pb.direction) = true) :
    Chain.fromPb pb = .error .stateDecode := by
  rw [decide_eq_true_iff, BitVec.le_def] at h
  have hne0 : pb.direction ≠ 0#32 := by
    intro heq; rw [heq] at h; simp at h
  have hne1 : pb.direction ≠ 1#32 := by
    intro heq; rw [heq] at h; simp at h
  simp [Chain.fromPb, Direction.fromI32?, hne0, hne1, Bind.bind, Except.bind]

theorem fromI32_of_lt_two {w : BitVec 32} (h : decide (2#32 ≤ w) = false) :
    ∃ dir : Direction, Direction.fromI32? w = some dir ∧ dir.toI32 = w := by
  rw [decide_eq_false_iff_not, BitVec.le_def] at h
  have h2 : (2#32 : BitVec 32).toNat = 2 := rfl
  by_cases h0 : w.toNat = 0
  · have hw0 : w = 0#32 := BitVec.eq_of_toNat_eq h0
    subst hw0; exact ⟨.a2b, rfl, rfl⟩
  · have h1 : w.toNat = 1 := by omega
    have hw1 : w = 1#32 := BitVec.eq_of_toNat_eq h1
    subst hw1; exact ⟨.b2a, rfl, rfl⟩

theorem mul_inv7_div112 {k : Nat} (hk : k * 112 < 2 ^ 63) :
    (BitVec.ofNat 64 (k * 112) >>> 4) * 0x6db6db6db6db6db7#64 = BitVec.ofNat 64 k := by
  have hshr : BitVec.ofNat 64 (k * 112) >>> 4 = BitVec.ofNat 64 k * 7#64 := by
    have hk' : (BitVec.ofNat 64 k).toNat = k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.shiftRight_eq_div_pow, BitVec.toNat_mul, hk',
      show (7#64 : BitVec 64).toNat = 7 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    change (k * 112) / 16 = k * 7
    omega
  rw [hshr, BitVec.mul_assoc,
    show (7#64 : BitVec 64) * 0x6db6db6db6db6db7#64 = 1#64 by decide,
    BitVec.mul_one]

theorem sub_ofNat112_mul_inv7 {base : BitVec 64} {a b : Nat}
    (hle : a ≤ b) (hb : b * 112 < 2 ^ 63) :
    (((base + BitVec.ofNat 64 (b * 112) - (base + BitVec.ofNat 64 (a * 112))) >>> 4) *
        0x6db6db6db6db6db7#64) =
      BitVec.ofNat 64 (b - a) := by
  have hdiff : base + BitVec.ofNat 64 (b * 112) - (base + BitVec.ofNat 64 (a * 112)) =
      BitVec.ofNat 64 ((b - a) * 112) := by
    have h1 : base + BitVec.ofNat 64 (b * 112) - (base + BitVec.ofNat 64 (a * 112)) =
        BitVec.ofNat 64 (b * 112) - BitVec.ofNat 64 (a * 112) := by bv_omega
    rw [h1]
    apply BitVec.eq_of_toNat_eq
    have hbt : (BitVec.ofNat 64 (b * 112)).toNat = b * 112 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hat : (BitVec.ofNat 64 (a * 112)).toNat = a * 112 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hat, hbt]; exact Nat.mul_le_mul_right 112 hle),
      hbt, hat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.sub_mul]
  rw [hdiff]
  exact mul_inv7_div112 (by omega)

@[simp] theorem niche_cmn1_true :
    (vecNoneNicheWord + BitVec.zeroExtend 64 1#12 == 0#64) = true := by decide

theorem some_cmn1_false {cap : Nat} (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap + BitVec.zeroExtend 64 1#12 == 0#64) = false := by
  have hc' : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [Bool.eq_false_iff]
  intro heq
  rw [beq_iff_eq] at heq
  have ht := congrArg BitVec.toNat heq
  clear heq
  rw [BitVec.toNat_add, hc',
    show (BitVec.zeroExtend 64 1#12).toNat = 1 from rfl,
    show (0#64 : BitVec 64).toNat = 0 from rfl,
    Nat.mod_eq_of_lt (by omega)] at ht
  omega

private theorem bv64_and_not32_eq_zero {x : BitVec 64}
    (h : x &&& 0xffffffffffffffdf#64 = 0#64) : x = 0#64 ∨ x = 32#64 := by
  have hdecomp : x = (x &&& 0xffffffffffffffdf#64) ||| (x &&& 32#64) := by
    rw [← BitVec.and_or_distrib_left,
      show (0xffffffffffffffdf#64 : BitVec 64) ||| 32#64 = 0xffffffffffffffff#64 by decide]
    exact (BitVec.and_allOnes).symm
  rw [h, BitVec.zero_or] at hdecomp
  have hbit : ∀ (b : Bool) (c : BitVec 64), c.getLsbD 5 = b →
      (∀ i < 64, i ≠ 5 → c.getLsbD i = false) → (x &&& 32#64).getLsbD 5 = b → x = c := by
    intro b c hc5 hco hx5
    rw [hdecomp]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases hi5 : i = 5
    · subst hi5; exact hx5.trans hc5.symm
    · rw [BitVec.getLsbD_and, show (32#64 : BitVec 64).getLsbD i = false by decide +revert,
        Bool.and_false, hco i hi hi5]
  cases hx5 : (x &&& 32#64).getLsbD 5
  · exact Or.inl (hbit false 0#64 rfl (fun _ _ _ => by simp) hx5)
  · exact Or.inr (hbit true 32#64 rfl (fun i hi hne => by decide +revert) hx5)

theorem ced_fromPb_ok_of_tst {pb : EpochDirectionPB} (hlen_lt : pb.next.length < 2 ^ 63)
    (htst : ((BitVec.ofNat 64 pb.next.length &&& 0xffffffffffffffdf#64) == 0#64) = true) :
    ChainEpochDirection.fromPb pb =
      .ok { ctr := pb.ctr, next := pb.next, prev := { data := pb.prev } } := by
  rw [beq_iff_eq] at htst
  rcases bv64_and_not32_eq_zero htst with h0 | h32
  · have ht := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
    have hemp : pb.next.isEmpty = true := List.isEmpty_iff.mpr (List.eq_nil_of_length_eq_zero ht)
    simp [ChainEpochDirection.fromPb, hemp]
  · have ht := congrArg BitVec.toNat h32
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show (32#64 : BitVec 64).toNat = 32 from rfl] at ht
    simp [ChainEpochDirection.fromPb, ht]

theorem ced_fromPb_err_of_tst {pb : EpochDirectionPB} (_hlen_lt : pb.next.length < 2 ^ 63)
    (htst : ((BitVec.ofNat 64 pb.next.length &&& 0xffffffffffffffdf#64) == 0#64) = false) :
    ChainEpochDirection.fromPb pb = .error .stateDecode := by
  have hne0 : pb.next.length ≠ 0 := by
    intro h0; rw [h0] at htst; simp at htst
  have hne32 : pb.next.length ≠ 32 := by
    intro h32; rw [h32] at htst; simp at htst
  have hne_emp : pb.next.isEmpty = false := by
    rw [Bool.eq_false_iff]; intro hemp
    exact hne0 (congrArg List.length (List.isEmpty_iff.mp hemp))
  simp [ChainEpochDirection.fromPb, hne_emp, hne32]

theorem linksFromPb_cons_ok {ep : ChainEpochPB} {rest : List ChainEpochPB}
    {s r : EpochDirectionPB} {cedS cedR : ChainEpochDirection}
    (hs : ep.send = some s) (hs_ok : ChainEpochDirection.fromPb s = .ok cedS)
    (hr : ep.recv = some r) (hr_ok : ChainEpochDirection.fromPb r = .ok cedR) :
    Chain.linksFromPb (ep :: rest) =
      (Chain.linksFromPb rest).map ({ send := cedS, recv := cedR } :: ·) := by
  rcases htl : Chain.linksFromPb rest with err | tail <;>
    simp [Chain.linksFromPb, hs, hs_ok, hr, hr_ok, htl, Bind.bind, Except.bind,
      Pure.pure, Except.pure, Except.map]

theorem linksFromPb_cons_err {ep : ChainEpochPB} {rest : List ChainEpochPB}
    (herr : ep.send = none ∨
      (∃ s, ep.send = some s ∧ ChainEpochDirection.fromPb s = .error .stateDecode) ∨
      (∃ s cedS, ep.send = some s ∧ ChainEpochDirection.fromPb s = .ok cedS ∧ ep.recv = none) ∨
      (∃ s cedS r, ep.send = some s ∧ ChainEpochDirection.fromPb s = .ok cedS ∧
        ep.recv = some r ∧ ChainEpochDirection.fromPb r = .error .stateDecode)) :
    Chain.linksFromPb (ep :: rest) = .error .stateDecode := by
  rcases herr with hs0 | ⟨s, hs, hse⟩ | ⟨s, cedS, hs, hsok, hr0⟩ | ⟨s, cedS, r, hs, hsok, hr, hre⟩
  · simp [Chain.linksFromPb, hs0, Bind.bind, Except.bind]
  · simp [Chain.linksFromPb, hs, hse, Bind.bind, Except.bind]
  · simp [Chain.linksFromPb, hs, hsok, hr0, Bind.bind, Except.bind]
  · simp [Chain.linksFromPb, hs, hsok, hr, hre, Bind.bind, Except.bind]

/-! ## 2. Right-Associated 56-Byte `EpochDirectionPB` & 80-Byte `ChainPB` Flattening -/

/-- Right-associated 56-byte header byte list of `Some pb : Option EpochDirectionPB`. -/
@[expose] def dirHdr56 (capN : Nat) (ptrN : BitVec 64) (lenN : Nat)
    (capP : Nat) (ptrP : BitVec 64) (lenP : Nat) (ctr : BitVec 32)
    (pad : List (BitVec 8)) : List (BitVec 8) :=
  leBytes64 (BitVec.ofNat 64 capN) ++
    (leBytes64 ptrN ++
      (leBytes64 (BitVec.ofNat 64 lenN) ++
        (leBytes64 (BitVec.ofNat 64 capP) ++
          (leBytes64 ptrP ++
            (leBytes64 (BitVec.ofNat 64 lenP) ++
              (leBytes32 ctr ++ pad))))))

theorem dirHdr56_length {capN : Nat} {ptrN : BitVec 64} {lenN capP : Nat}
    {ptrP : BitVec 64} {lenP : Nat} {ctr : BitVec 32} {pad : List (BitVec 8)}
    (hpad : pad.length = 4) :
    (dirHdr56 capN ptrN lenN capP ptrP lenP ctr pad).length = 56 := by
  simp [dirHdr56, hpad]

/-- Heap backing of the two `Vec<u8>` fields (`next` and `prev`) of an `EpochDirectionPB`. -/
@[expose] def DirVecHeaps (block : BitVec 64 → Nat → SepProp)
    (capN : Nat) (ptrN : BitVec 64) (next : List (BitVec 8))
    (capP : Nat) (ptrP : BitVec 64) (prev : List (BitVec 8)) : SepProp :=
  (if capN = 0 then emp
   else ptsTo ptrN .full next ∗
     ptsToUninit (ptrN + BitVec.ofNat 64 next.length) (capN - next.length) ∗
     block ptrN capN) ∗
  (if capP = 0 then emp
   else ptsTo ptrP .full prev ∗
     ptsToUninit (ptrP + BitVec.ofNat 64 prev.length) (capP - prev.length) ∗
     block ptrP capP)

private theorem dirHdr56_ptsTo_eq (ptr : BitVec 64)
    (capN : Nat) (ptrN : BitVec 64) (lenN capP : Nat) (ptrP : BitVec 64) (lenP : Nat)
    (ctr : BitVec 32) (pad : List (BitVec 8)) (hpad : pad.length = 4) :
    (ptsToU64 ptr .full (BitVec.ofNat 64 capN) ∗
      ptsToU64 (ptr + 8#64) .full ptrN ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 lenN) ∗
      ptsToU64 (ptr + 0x18#64) .full (BitVec.ofNat 64 capP) ∗
      ptsToU64 (ptr + 0x18#64 + 8#64) .full ptrP ∗
      ptsToU64 (ptr + 0x18#64 + 16#64) .full (BitVec.ofNat 64 lenP) ∗
      ptsToU32 (ptr + 0x30#64) .full ctr ∗
      ptsTo (ptr + 0x34#64) .full pad) =
    ptsTo ptr .full (dirHdr56 capN ptrN lenN capP ptrP lenP ctr pad) := by
  unfold dirHdr56
  rw [ptsTo_append (by simp [hpad]),
    show BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 capN)).length = 8#64 from rfl,
    ptsTo_append (by simp [hpad]),
    show ptr + 8#64 + BitVec.ofNat 64 (leBytes64 ptrN).length = ptr + 16#64 from
      addr_add_nat_add ptr 8 8,
    ptsTo_append (by simp [hpad]),
    show ptr + 16#64 + BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 lenN)).length =
      ptr + 0x18#64 from addr_add_nat_add ptr 16 8,
    ptsTo_append (by simp [hpad]),
    show BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 capP)).length = 8#64 from rfl,
    ptsTo_append (by simp [hpad]),
    show ptr + 0x18#64 + 8#64 + BitVec.ofNat 64 (leBytes64 ptrP).length =
      ptr + 0x18#64 + 16#64 from addr_add_nat_add (ptr + 0x18#64) 8 8,
    ptsTo_append (by simp [hpad]),
    show ptr + 0x18#64 + 16#64 + BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 lenP)).length =
      ptr + 0x30#64 by
      rw [BitVec.add_assoc ptr, show (0x18#64 : BitVec 64) + 16#64 = 0x28#64 by decide]
      exact addr_add_nat_add ptr 40 8,
    ptsTo_append (by simp [hpad]),
    show ptr + 0x30#64 + BitVec.ofNat 64 (leBytes32 ctr).length = ptr + 0x34#64 from
      addr_add_nat_add ptr 48 4]
  rfl

private theorem spqrByteVec_pack (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap) (hcap : cap < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      (if cap = 0 then emp
       else ptsTo bufPtr .full bs ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
         block bufPtr cap)) ⊢
    SpqrByteVecOwn block hdrPtr .full bs := by
  unfold SpqrByteVecOwn
  apply Entails.trans _ (sepExists_intro _ cap)
  apply Entails.trans _ (sepExists_intro _ bufPtr)
  simp only [ite_true]
  exact pure_sepConj_intro_left ⟨hhdr, hle, hcap, hne, hbnd⟩ (by sep_cancel)

theorem epochDirPBOwn_to_flat56 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (pb : EpochDirectionPB) :
    EpochDirectionPBOwn block ptr .full pb ⊢
      ∃ₛ (capN capP : Nat) (ptrN ptrP : BitVec 64) (pad : List (BitVec 8)),
        ⌜ptr.toNat + 56 ≤ 2 ^ 64 ∧ pad.length = 4 ∧
          pb.next.length ≤ capN ∧ capN < 2 ^ 63 ∧ ptrN ≠ 0#64 ∧ ptrN.toNat + capN ≤ 2 ^ 64 ∧
          pb.prev.length ≤ capP ∧ capP < 2 ^ 63 ∧ ptrP ≠ 0#64 ∧ ptrP.toNat + capP ≤ 2 ^ 64⌝ ∗
        ptsTo ptr .full
          (dirHdr56 capN ptrN pb.next.length capP ptrP pb.prev.length pb.ctr pad) ∗
        DirVecHeaps block capN ptrN pb.next capP ptrP pb.prev := by
  unfold EpochDirectionPBOwn SpqrByteVecOwn
  apply sepExists_elim; intro pad
  apply pure_sepConj_elim_left; rintro ⟨hptr, hpad⟩
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro capN
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro ptrN
  rw [sepConj_comm, sepExists_sepConj_left, sepExists_sepConj_left]; apply sepExists_elim; intro capP
  rw [sepExists_sepConj_left, sepExists_sepConj_left]; apply sepExists_elim; intro ptrP
  simp only [ite_true]
  refine Entails.trans (by
    unfold DirVecHeaps
    sep_cancel :
      _ ⊢
        ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ pb.next.length ≤ capN ∧ capN < 2 ^ 63 ∧
            ptrN ≠ 0#64 ∧ ptrN.toNat + capN ≤ 2 ^ 64⌝ ∗
          ⌜(ptr + 0x18#64).toNat + 24 ≤ 2 ^ 64 ∧ pb.prev.length ≤ capP ∧ capP < 2 ^ 63 ∧
              ptrP ≠ 0#64 ∧ ptrP.toNat + capP ≤ 2 ^ 64⌝ ∗
          (ptsToU64 ptr .full (BitVec.ofNat 64 capN) ∗ ptsToU64 (ptr + 8#64) .full ptrN ∗
            ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 pb.next.length) ∗
            ptsToU64 (ptr + 0x18#64) .full (BitVec.ofNat 64 capP) ∗
            ptsToU64 (ptr + 0x18#64 + 8#64) .full ptrP ∗
            ptsToU64 (ptr + 0x18#64 + 16#64) .full (BitVec.ofNat 64 pb.prev.length) ∗
            ptsToU32 (ptr + 0x30#64) .full pb.ctr ∗ ptsTo (ptr + 0x34#64) .full pad) ∗
          DirVecHeaps block capN ptrN pb.next capP ptrP pb.prev) ?_
  apply pure_sepConj_elim_left; rintro ⟨_, hlnN, hcapN, hneN, hbN⟩
  apply pure_sepConj_elim_left; rintro ⟨_, hlnP, hcapP, hneP, hbP⟩
  rw [dirHdr56_ptsTo_eq ptr capN ptrN pb.next.length capP ptrP pb.prev.length pb.ctr pad hpad]
  apply Entails.trans _ (sepExists_intro _ capN)
  apply Entails.trans _ (sepExists_intro _ capP)
  apply Entails.trans _ (sepExists_intro _ ptrN)
  apply Entails.trans _ (sepExists_intro _ ptrP)
  apply Entails.trans _ (sepExists_intro _ pad)
  exact pure_sepConj_intro_left
    ⟨hptr, hpad, hlnN, hcapN, hneN, hbN, hlnP, hcapP, hneP, hbP⟩ Entails.rfl

theorem flat56_to_chainEpochDirOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (pb : EpochDirectionPB)
    (capN capP : Nat) (ptrN ptrP : BitVec 64) (pad : List (BitVec 8))
    (hptr : ptr.toNat + 56 ≤ 2 ^ 64) (hpad : pad.length = 4)
    (hlnN : pb.next.length ≤ capN) (hcapN : capN < 2 ^ 63)
    (hneN : ptrN ≠ 0#64) (hbN : ptrN.toNat + capN ≤ 2 ^ 64)
    (hlnP : pb.prev.length ≤ capP) (hcapP : capP < 2 ^ 63)
    (hneP : ptrP ≠ 0#64) (hbP : ptrP.toNat + capP ≤ 2 ^ 64) :
    (ptsTo ptr .full (dirHdr56 capN ptrN pb.next.length capP ptrP pb.prev.length pb.ctr pad) ∗
      DirVecHeaps block capN ptrN pb.next capP ptrP pb.prev) ⊢
      ChainEpochDirOwn block ptr .full
        { ctr := pb.ctr, next := pb.next, prev := { data := pb.prev } } := by
  rw [← dirHdr56_ptsTo_eq ptr capN ptrN pb.next.length capP ptrP pb.prev.length pb.ctr pad hpad]
  unfold ChainEpochDirOwn DirVecHeaps
  apply Entails.trans _ (sepExists_intro _ pad)
  refine pure_sepConj_intro_left ⟨hptr, hpad⟩ ?_
  have hN := spqrByteVec_pack block ptr ptrN capN pb.next (by omega) hlnN hcapN hneN hbN
  have hP := spqrByteVec_pack block (ptr + 0x18#64) ptrP capP pb.prev
    (add_ofNat_bound (n1 := 24) (n2 := 24) (by omega)) hlnP hcapP hneP hbP
  refine Entails.trans ?_
    (sepConj_mono hN (sepConj_mono hP (sepConj_mono Entails.rfl Entails.rfl)))
  sep_cancel

theorem optNone_to_flat56 (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) :
    OptEpochDirectionPBOwn block ptr .full none ⊢
      ∃ₛ tail48 : List (BitVec 8),
        ⌜ptr.toNat + 56 ≤ 2 ^ 64 ∧ tail48.length = 48⌝ ∗
        ptsTo ptr .full (leBytes64 vecNoneNicheWord ++ tail48) := by
  unfold OptEpochDirectionPBOwn
  apply sepExists_elim; intro tail48
  apply pure_sepConj_elim_left; rintro ⟨hptr, htail⟩
  have hjoin :
      (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail48) =
      ptsTo ptr .full (leBytes64 vecNoneNicheWord ++ tail48) := by
    rw [ptsTo_append (by simp [htail])]
    rfl
  rw [hjoin]
  apply Entails.trans _ (sepExists_intro _ tail48)
  exact pure_sepConj_intro_left ⟨hptr, htail⟩ Entails.rfl

/-- Right-associated 80-byte header byte list of `pqrpb::Chain`. -/
@[expose] def chainPBHdr80 (cap : Nat) (bufPtr : BitVec 64) (linksLen : Nat)
    (nrCap : Nat) (nrBufPtr : BitVec 64) (nrLen : Nat)
    (curEp sendEp : BitVec 64) (pTag : BitVec 32) (pTail8 : List (BitVec 8))
    (dir : BitVec 32) : List (BitVec 8) :=
  leBytes64 (BitVec.ofNat 64 cap) ++
    (leBytes64 bufPtr ++
      (leBytes64 (BitVec.ofNat 64 linksLen) ++
        (leBytes64 (BitVec.ofNat 64 nrCap) ++
          (leBytes64 nrBufPtr ++
            (leBytes64 (BitVec.ofNat 64 nrLen) ++
              (leBytes64 curEp ++
                (leBytes64 sendEp ++
                  (leBytes32 pTag ++
                    (pTail8 ++ leBytes32 dir)))))))))

theorem chainPBHdr80_length {cap : Nat} {bufPtr : BitVec 64} {linksLen nrCap : Nat}
    {nrBufPtr : BitVec 64} {nrLen : Nat} {curEp sendEp : BitVec 64}
    {pTag : BitVec 32} {pTail8 : List (BitVec 8)} {dir : BitVec 32}
    (hpTail : pTail8.length = 8) :
    (chainPBHdr80 cap bufPtr linksLen nrCap nrBufPtr nrLen curEp sendEp pTag pTail8 dir).length =
      80 := by
  simp [chainPBHdr80, hpTail]

theorem optParams_to_flat12 (ptr : BitVec 64) (opt : Option ChainParamsPB) :
    OptChainParamsPBOwn ptr .full opt ⊢
      ∃ₛ (pTag : BitVec 32) (pTail8 : List (BitVec 8)),
        ⌜ptr.toNat + 12 ≤ 2 ^ 64 ∧ pTail8.length = 8 ∧
          (match opt with
           | none => pTag = 0#32
           | some p => pTag = 1#32 ∧ pTail8 = leBytes32 p.maxJump ++ leBytes32 p.maxOooKeys)⌝ ∗
        ptsTo ptr .full (leBytes32 pTag ++ pTail8) := by
  cases opt with
  | none =>
    unfold OptChainParamsPBOwn
    apply sepExists_elim; intro tail8
    apply pure_sepConj_elim_left; rintro ⟨hptr, ht8⟩
    have hjoin :
        (ptsToU32 ptr .full 0#32 ∗ ptsTo (ptr + 4#64) .full tail8) =
        ptsTo ptr .full (leBytes32 0#32 ++ tail8) := by
      rw [ptsTo_append (by simp [ht8])]; rfl
    rw [hjoin]
    apply Entails.trans _ (sepExists_intro _ 0#32)
    apply Entails.trans _ (sepExists_intro _ tail8)
    exact pure_sepConj_intro_left ⟨hptr, ht8, rfl⟩ Entails.rfl
  | some p =>
    unfold OptChainParamsPBOwn
    apply pure_sepConj_elim_left; intro hptr
    have hjoin :
        (ptsToU32 ptr .full 1#32 ∗
          ptsToU32 (ptr + 4#64) .full p.maxJump ∗
          ptsToU32 (ptr + 8#64) .full p.maxOooKeys) =
        ptsTo ptr .full (leBytes32 1#32 ++ (leBytes32 p.maxJump ++ leBytes32 p.maxOooKeys)) := by
      rw [ptsTo_append (by simp),
        show BitVec.ofNat 64 (leBytes32 1#32).length = 4#64 from rfl,
        ptsTo_append (by simp),
        show ptr + 4#64 + BitVec.ofNat 64 (leBytes32 p.maxJump).length = ptr + 8#64 from
          addr_add_nat_add ptr 4 4]
      rfl
    rw [hjoin]
    apply Entails.trans _ (sepExists_intro _ 1#32)
    apply Entails.trans _ (sepExists_intro _ (leBytes32 p.maxJump ++ leBytes32 p.maxOooKeys))
    exact pure_sepConj_intro_left ⟨hptr, by simp, rfl, rfl⟩ Entails.rfl

theorem chainResultOwn_err_stateDecode_of_parts (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (errBs tail56 : List (BitVec 8))
    (hsret : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (herr_len : errBs.length = 24) (herr0 : errBs[0]? = some 0#8)
    (htail_len : tail56.length = 56) :
    (ptsToU64 sretPtr .full vecNoneNicheWord ∗
      ptsTo (sretPtr + 8#64) .full errBs ∗
      ptsTo (sretPtr + 0x20#64) .full tail56) ⊢
      ChainResultOwn block sretPtr .full (.error .stateDecode) := by
  unfold ChainResultOwn SpqrErrorOwn
  apply Entails.trans _ (sepExists_intro _ tail56)
  refine pure_sepConj_intro_left ⟨hsret, htail_len⟩ ?_
  have herr_bnd : (sretPtr + 8#64).toNat + 0x18 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 8) (n2 := 24) (by omega)
  have herr : ptsTo (sretPtr + 8#64) .full errBs ⊢
      ∃ₛ bs : List (BitVec 8),
        ⌜(sretPtr + 8#64).toNat + 0x18 ≤ 2 ^ 64 ∧ SpqrErrorBytesMatch bs .stateDecode⌝ ∗
        ptsTo (sretPtr + 8#64) .full bs ∗ emp := by
    apply Entails.trans _ (sepExists_intro _ errBs)
    refine pure_sepConj_intro_left ⟨herr_bnd, herr_len, herr0, trivial⟩ ?_
    sep_cancel
  refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepConj_mono herr Entails.rfl))
  sep_cancel

end LibsignalBinary.Proofs.Spqr.ChainFromPbPure
