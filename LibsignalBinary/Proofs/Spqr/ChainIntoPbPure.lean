/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Spqr.RelocOwn

/-!
# SPQR v1.6.0 `Chain::into_pb` Pure Shuffle & Relocation Helpers (`ChainIntoPbPure`)

Proves the pure `BitVec 64` magic-multiplier `/ 7` identity, the 148-byte stack-staging
`writeSlice`/`readSlice` byte-shuffle identity `intoPb_elem_shuffle_eq`, and the
`ChainEpochOwn -> ChainEpochPBOwn` header detach/reattach combinators used by `ChainIntoPb` in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainIntoPbPure

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Entails Reaches
  ptsTo ptsToU32
  sepExists_intro sepExists_elim sepExists_sepConj_left
  sepConj_mono sepConj_mono_left sepConj_comm
  pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append
)
open Carbon.Pure (
  readSlice writeSlice readSlice_length writeSlice_length
  leBytes32_word32OfBytesLE leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE
)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoVerification.LibsignalSpqrV1 (
  ChainEpochDirection ChainEpoch ChainEpochPB
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn ChainEpochDirOwn EpochDirectionPBOwn OptEpochDirectionPBOwn
  ChainEpochOwn ChainEpochPBOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (add_ofNat_bound addr_add_nat_add)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable relocatable_ptsToU32 relocatable_spqrByteVecOwn
)

/-! ## 1. Pure Arithmetic & `writeSlice`/`readSlice` Shuffle Lemmas -/

theorem intoPb_len_le_max {n : Nat} (hmax : 112 * n ≤ MAX_MALLOC_REQ) :
    decide (BitVec.ofNat 64 n ≤ 0x0124924924924924#64) = true := by
  dsimp only [MAX_MALLOC_REQ] at hmax
  rw [decide_eq_true_iff, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change n ≤ 82351536043346212; omega

theorem ofNat64_sub {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]
  simp only [BitVec.toNat_ofNat]; omega

theorem ofNat64_add {a b : Nat} (hab : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  have := hab; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem decide_ofNat64_lt_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    decide (BitVec.ofNat 64 a < BitVec.ofNat 64 b) = decide (a < b) := by
  by_cases h : a < b <;>
    simp only [h, decide_true, decide_false, decide_eq_true_iff, decide_eq_false_iff_not,
      BitVec.lt_def, BitVec.toNat_ofNat] <;> omega

theorem intoPb_umulh_div7 {n : Nat} (hn1 : 1 ≤ n) (hn : n * 112 < 2 ^ 63) :
    ((((BitVec.ofNat 64 (n * 112) - 112#64) >>> 4).zeroExtend 128 *
        (0x2492492492492493#64 : BitVec 64).zeroExtend 128) >>> 64).truncate 64 =
      BitVec.ofNat 64 (n - 1) := by
  have hsub : BitVec.ofNat 64 (n * 112) - 112#64 = BitVec.ofNat 64 ((n - 1) * 112) := by
    rw [show (112#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl, ofNat64_sub (by omega) (by omega)]
    congr 1; omega
  have hshr : (BitVec.ofNat 64 ((n - 1) * 112)) >>> 4 = BitVec.ofNat 64 ((n - 1) * 7) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    change ((n - 1) * 112) / 16 = (n - 1) * 7; omega
  rw [hsub, hshr]; apply BitVec.eq_of_toNat_eq
  have hm : ((0x2492492492492493#64 : BitVec 64).zeroExtend 128).toNat = 2635249153387078803 := rfl
  have hk : ((BitVec.ofNat 64 ((n - 1) * 7)).zeroExtend 128).toNat = (n - 1) * 7 := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, hk, hm, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmul : (n - 1) * 7 * 2635249153387078803 = (n - 1) * 18446744073709551616 + (n - 1) * 5 := by
    omega
  rw [hmul]; omega

theorem leBytes128_w128_slice {bs : List (BitVec 8)} {off len k : Nat}
    (hb : off + len ≤ bs.length) (hk : k + 16 ≤ len) :
    leBytes128 (word128OfBytesLE (readSlice bs off len) k) = readSlice bs (off + k) 16 := by
  have hrl : (readSlice bs off len).length = len := readSlice_length hb
  rw [leBytes128_word128OfBytesLE (by omega)]
  unfold readSlice
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]

theorem leBytes64_w64_slice {bs : List (BitVec 8)} {off : Nat}
    (hb : off + 8 ≤ bs.length) :
    leBytes64 (word64OfBytesLE (readSlice bs off 8) 0) = readSlice bs off 8 := by
  have hrl : (readSlice bs off 8).length = 8 := readSlice_length hb
  rw [leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

theorem leBytes32_w32_zext_slice {bs : List (BitVec 8)} {off : Nat}
    (hb : off + 4 ≤ bs.length) :
    leBytes32 (((word32OfBytesLE (readSlice bs off 4) 0).zeroExtend 64).truncate 32) =
      readSlice bs off 4 := by
  have htr : ((word32OfBytesLE (readSlice bs off 4) 0).zeroExtend 64).truncate 32 =
      word32OfBytesLE (readSlice bs off 4) 0 := by simp
  have hrl : (readSlice bs off 4).length = 4 := readSlice_length hb
  rw [htr, leBytes32_word32OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

private def fRead {α : Type} (f : Nat → α) (off : Nat) : Nat → α :=
  fun i => f (off + i)

private def fWrite {α : Type} (f : Nat → α) (off len : Nat) (p : Nat → α) : Nat → α :=
  fun i => if off ≤ i ∧ i < off + len then p (i - off) else f i

private def fApp {α : Type} (p1 : Nat → α) (n1 : Nat) (p2 : Nat → α) : Nat → α :=
  fun i => if i < n1 then p1 i else p2 (i - n1)

private theorem fWrite_map {α β : Type} (g : α → β) (f p : Nat → α) (off len i : Nat) :
    g (fWrite f off len p i) = fWrite (g ∘ f) off len (g ∘ p) i := by
  unfold fWrite; split <;> rfl

private theorem fApp_map {α β : Type} (g : α → β) (p1 p2 : Nat → α) (n1 i : Nat) :
    g (fApp p1 n1 p2 i) = fApp (g ∘ p1) n1 (g ∘ p2) i := by
  unfold fApp; split <;> rfl

private inductive SrcByte | src (i : Nat) | stk (i : Nat) | dst (i : Nat)
  deriving DecidableEq

private def evalTag (src stk dst : Nat → Option (BitVec 8)) : SrcByte → Option (BitVec 8)
  | .src i => src i
  | .stk i => stk i
  | .dst i => dst i

private def fShuffle {α : Type} (src stk dst : Nat → α) : Nat → α :=
  let s1 := fWrite stk 124 16 (fRead src 80)
  let s2 := fWrite s1 140 8 (fRead src 96)
  let s3 := fWrite s2 92 8 (fRead src 40)
  let s4 := fWrite s3 52 16 (fRead src 0)
  let s5 := fWrite s4 76 16 (fRead src 24)
  let s6 := fWrite s5 116 8 (fRead src 72)
  let s7 := fWrite s6 100 16 (fRead src 56)
  let s8 := fWrite s7 36 16 (fRead s5 132)
  let s9 := fWrite s8 68 8 (fRead src 16)
  let s10 := fWrite s9 20 16 (fRead s8 116)
  let s11 := fWrite s10 4 16 (fRead s8 100)
  let d1 := fWrite dst 48 4 (fRead src 48)
  let d2 := fWrite d1 32 16 (fRead s10 84)
  let d3 := fWrite d2 16 16 (fRead s10 68)
  let d4 := fWrite d3 0 16 (fRead s11 52)
  let d5 := fWrite d4 68 32 (fApp (fRead s11 16) 16 (fRead s11 32))
  let d6 := fWrite d5 52 16 (fRead s11 0)
  fWrite d6 100 8 (fApp (fRead s11 48) 4 (fRead src 104))

private def fExpected {α : Type} (src stk dst : Nat → α) : Nat → α :=
  fApp (fRead src 0) 52 (fApp (fRead stk 0) 4 (fApp (fRead src 56) 52 (fRead dst 108)))

private theorem fShuffle_tag_eq :
    ∀ i : Fin 112,
      fShuffle SrcByte.src SrcByte.stk SrcByte.dst i.val =
        fExpected SrcByte.src SrcByte.stk SrcByte.dst i.val := by
  decide

private theorem fWrite_comp {α β : Type} (g : α → β) (f p : Nat → α) (off len : Nat) :
    g ∘ fWrite f off len p = fWrite (g ∘ f) off len (g ∘ p) :=
  funext fun i => fWrite_map g f p off len i

private theorem fApp_comp {α β : Type} (g : α → β) (p1 p2 : Nat → α) (n1 : Nat) :
    g ∘ fApp p1 n1 p2 = fApp (g ∘ p1) n1 (g ∘ p2) :=
  funext fun i => fApp_map g p1 p2 n1 i

private theorem fRead_comp {α β : Type} (g : α → β) (f : Nat → α) (off : Nat) :
    g ∘ fRead f off = fRead (g ∘ f) off := rfl

private theorem fShuffle_map {α β : Type} (g : α → β) (src stk dst : Nat → α) (i : Nat) :
    g (fShuffle src stk dst i) = fShuffle (g ∘ src) (g ∘ stk) (g ∘ dst) i := by
  unfold fShuffle
  simp only [fWrite_map g, fWrite_comp g, fApp_comp g, fRead_comp g]

private theorem fExpected_map {α β : Type} (g : α → β) (src stk dst : Nat → α) (i : Nat) :
    g (fExpected src stk dst i) = fExpected (g ∘ src) (g ∘ stk) (g ∘ dst) i := by
  unfold fExpected; simp only [fApp_map g, fApp_comp g, fRead_comp g]

private theorem fShuffle_eq (src stk dst : Nat → Option (BitVec 8)) {i : Nat} (hi : i < 112) :
    fShuffle src stk dst i = fExpected src stk dst i := by
  have h := congrArg (evalTag src stk dst) (fShuffle_tag_eq ⟨i, hi⟩)
  rw [fShuffle_map (evalTag src stk dst), fExpected_map (evalTag src stk dst)] at h
  exact h

private theorem ws_step {bs patch : List (BitVec 8)} {f p : Nat → Option (BitVec 8)} {N : Nat}
    (off n : Nat) (hN : bs.length = N) (hbs : ∀ i, bs[i]? = f i)
    (hp : patch.length = n ∧ ∀ i < n, patch[i]? = p i) (hw : off + n ≤ N) :
    (writeSlice bs off patch).length = N ∧
      ∀ i, (writeSlice bs off patch)[i]? = fWrite f off n p i := by
  have ht : (bs.take off).length = off := List.length_take_of_le (by omega)
  refine ⟨(writeSlice_length (hp.1 ▸ hN ▸ hw)).trans hN, fun i => ?_⟩
  unfold writeSlice fWrite
  rw [List.append_assoc, List.getElem?_append]
  by_cases h1 : i < off
  · have hn : ¬ (off ≤ i ∧ i < off + n) := by omega
    simp only [hn, ht, h1, ite_true, ite_false, List.getElem?_take_of_lt h1, hbs]
  · simp only [Nat.not_lt.mp h1, true_and, ht, h1, ite_false, List.getElem?_append, hp.1]
    by_cases h2 : i < off + n
    · have h2' : i - off < n := by omega
      simp only [h2, h2', ite_true, hp.2 _ h2']
    · have h2' : ¬ i - off < n := by omega
      simp only [h2, h2', ite_false, List.getElem?_drop, hbs,
        show off + n + (i - off - n) = i by omega]

private theorem rs_fn {bs : List (BitVec 8)} {f : Nat → Option (BitVec 8)} {off len : Nat}
    (hbs : ∀ i, bs[i]? = f i) : ∀ i < len, (readSlice bs off len)[i]? = fRead f off i :=
  fun i hi => by simp only [readSlice, fRead, List.getElem?_take, hi, ite_true, List.getElem?_drop, hbs]

private theorem app_fn {a b : List (BitVec 8)} {fa fb : Nat → Option (BitVec 8)} {na nb : Nat}
    (ha : a.length = na ∧ ∀ i < na, a[i]? = fa i) (hb : b.length = nb ∧ ∀ i < nb, b[i]? = fb i) :
    (a ++ b).length = na + nb ∧ ∀ i < na + nb, (a ++ b)[i]? = fApp fa na fb i := by
  refine ⟨by rw [List.length_append, ha.1, hb.1], fun i hi => ?_⟩
  unfold fApp; rw [List.getElem?_append, ha.1]
  by_cases h : i < na
  · simp only [h, ite_true, ha.2 i h]
  · simp only [h, ite_false, hb.2 (i - na) (by omega)]

private theorem w128_fn {bs : List (BitVec 8)} {f : Nat → Option (BitVec 8)} {N : Nat}
    (off len k : Nat) (hN : bs.length = N) (hbs : ∀ i, bs[i]? = f i)
    (hb : off + len ≤ N) (hk : k + 16 ≤ len) :
    (leBytes128 (word128OfBytesLE (readSlice bs off len) k)).length = 16 ∧
      ∀ i < 16, (leBytes128 (word128OfBytesLE (readSlice bs off len) k))[i]? = fRead f (off + k) i := by
  rw [leBytes128_w128_slice (hN ▸ hb) hk]
  exact ⟨readSlice_length (by omega), rs_fn hbs⟩

private theorem w64_fn {bs : List (BitVec 8)} {f : Nat → Option (BitVec 8)} {N : Nat}
    (off : Nat) (hN : bs.length = N) (hbs : ∀ i, bs[i]? = f i) (hb : off + 8 ≤ N) :
    (leBytes64 (word64OfBytesLE (readSlice bs off 8) 0)).length = 8 ∧
      ∀ i < 8, (leBytes64 (word64OfBytesLE (readSlice bs off 8) 0))[i]? = fRead f off i := by
  rw [leBytes64_w64_slice (hN ▸ hb)]
  exact ⟨readSlice_length (hN ▸ hb), rs_fn hbs⟩

private theorem w32_fn {bs : List (BitVec 8)} {f : Nat → Option (BitVec 8)} {N : Nat}
    (off : Nat) (hN : bs.length = N) (hbs : ∀ i, bs[i]? = f i) (hb : off + 4 ≤ N) :
    (leBytes32 (((word32OfBytesLE (readSlice bs off 4) 0).zeroExtend 64).truncate 32)).length = 4 ∧
      ∀ i < 4, (leBytes32 (((word32OfBytesLE (readSlice bs off 4) 0).zeroExtend 64).truncate 32))[i]? =
        fRead f off i := by
  rw [leBytes32_w32_zext_slice (hN ▸ hb)]
  exact ⟨readSlice_length (hN ▸ hb), rs_fn hbs⟩

/-- Exact stack-staging byte-shuffle identity for one 112-byte `ChainEpoch -> ChainEpochPB`
iteration in `Chain::into_pb` (both Loop 1 `0x12c..0x1c8` and Loop 2 `0x200..0x29c`). -/
theorem intoPb_elem_shuffle_eq
    (bsSend padSend bsRecv padRecv stkBs dstInit : List (BitVec 8))
    (hs : bsSend.length = 52) (hps : padSend.length = 4)
    (hr : bsRecv.length = 52) (hpr : padRecv.length = 4)
    (hstk : stkBs.length = 148) (hdst : dstInit.length = 112) :
    let srcBs := bsSend ++ padSend ++ bsRecv ++ padRecv
    let s1 := writeSlice stkBs 124 (leBytes128 (word128OfBytesLE (readSlice srcBs 80 16) 0))
    let s2 := writeSlice s1 140 (leBytes64 (word64OfBytesLE (readSlice srcBs 96 8) 0))
    let s3 := writeSlice s2 92 (leBytes64 (word64OfBytesLE (readSlice srcBs 40 8) 0))
    let s4 := writeSlice s3 52 (leBytes128 (word128OfBytesLE (readSlice srcBs 0 16) 0))
    let s5 := writeSlice s4 76 (leBytes128 (word128OfBytesLE (readSlice srcBs 24 16) 0))
    let q1_a0 := word128OfBytesLE (readSlice s5 132 16) 0
    let s6 := writeSlice s5 116 (leBytes64 (word64OfBytesLE (readSlice srcBs 72 8) 0))
    let s7 := writeSlice s6 100 (leBytes128 (word128OfBytesLE (readSlice srcBs 56 16) 0))
    let s8 := writeSlice s7 36 (leBytes128 q1_a0)
    let q1_80 := word128OfBytesLE (readSlice s8 100 32) 0
    let q0_80 := word128OfBytesLE (readSlice s8 100 32) 16
    let s9 := writeSlice s8 68 (leBytes64 (word64OfBytesLE (readSlice srcBs 16 8) 0))
    let s10 := writeSlice s9 20 (leBytes128 q0_80)
    let q2_60 := word128OfBytesLE (readSlice s10 68 32) 0
    let q0_60 := word128OfBytesLE (readSlice s10 68 32) 16
    let s11 := writeSlice s10 4 (leBytes128 q1_80)
    let q1_50 := word128OfBytesLE (readSlice s11 52 16) 0
    let w_cs := ((word32OfBytesLE (readSlice srcBs 48 4) 0).zeroExtend 64).truncate 32
    let w_cr := ((word32OfBytesLE (readSlice srcBs 104 4) 0).zeroExtend 64).truncate 32
    let d1 := writeSlice dstInit 48 (leBytes32 w_cs)
    let d2 := writeSlice d1 32 (leBytes128 q0_60)
    let d3 := writeSlice d2 16 (leBytes128 q2_60)
    let d4 := writeSlice d3 0 (leBytes128 q1_50)
    let q0_3c := word128OfBytesLE (readSlice s11 32 16) 0
    let q1_2c := word128OfBytesLE (readSlice s11 16 16) 0
    let q2_1c := word128OfBytesLE (readSlice s11 0 16) 0
    let w_4c := ((word32OfBytesLE (readSlice s11 48 4) 0).zeroExtend 64).truncate 32
    let d5 := writeSlice d4 68 (leBytes128 q1_2c ++ leBytes128 q0_3c)
    let d6 := writeSlice d5 52 (leBytes128 q2_1c)
    let d7 := writeSlice d6 100 (leBytes32 w_4c ++ leBytes32 w_cr)
    s11.length = 148 ∧
      d7 = bsSend ++ stkBs.take 4 ++ bsRecv ++ dstInit.drop 108 := by
  intro srcBs s1 s2 s3 s4 s5 q1_a0 s6 s7 s8 q1_80 q0_80 s9 s10 q2_60 q0_60 s11 q1_50 w_cs w_cr
    d1 d2 d3 d4 q0_3c q1_2c q2_1c w_4c d5 d6 d7
  have hsrc : srcBs.length = 112 := by simp [srcBs, hs, hps, hr, hpr]
  have hfsrc : ∀ i : Nat, srcBs[i]? = srcBs[i]? := fun _ => rfl
  let fs1 := fWrite (stkBs[·]?) 124 16 (fRead (srcBs[·]?) 80)
  have h1 : s1.length = 148 ∧ ∀ i, s1[i]? = fs1 i :=
    ws_step 124 16 hstk (fun _ => rfl) (w128_fn 80 16 0 hsrc hfsrc (by decide) (by decide)) (by decide)
  let fs2 := fWrite fs1 140 8 (fRead (srcBs[·]?) 96)
  have h2 : s2.length = 148 ∧ ∀ i, s2[i]? = fs2 i :=
    ws_step 140 8 h1.1 h1.2 (w64_fn 96 hsrc hfsrc (by decide)) (by decide)
  let fs3 := fWrite fs2 92 8 (fRead (srcBs[·]?) 40)
  have h3 : s3.length = 148 ∧ ∀ i, s3[i]? = fs3 i :=
    ws_step 92 8 h2.1 h2.2 (w64_fn 40 hsrc hfsrc (by decide)) (by decide)
  let fs4 := fWrite fs3 52 16 (fRead (srcBs[·]?) 0)
  have h4 : s4.length = 148 ∧ ∀ i, s4[i]? = fs4 i :=
    ws_step 52 16 h3.1 h3.2 (w128_fn 0 16 0 hsrc hfsrc (by decide) (by decide)) (by decide)
  let fs5 := fWrite fs4 76 16 (fRead (srcBs[·]?) 24)
  have h5 : s5.length = 148 ∧ ∀ i, s5[i]? = fs5 i :=
    ws_step 76 16 h4.1 h4.2 (w128_fn 24 16 0 hsrc hfsrc (by decide) (by decide)) (by decide)
  let fs6 := fWrite fs5 116 8 (fRead (srcBs[·]?) 72)
  have h6 : s6.length = 148 ∧ ∀ i, s6[i]? = fs6 i :=
    ws_step 116 8 h5.1 h5.2 (w64_fn 72 hsrc hfsrc (by decide)) (by decide)
  let fs7 := fWrite fs6 100 16 (fRead (srcBs[·]?) 56)
  have h7 : s7.length = 148 ∧ ∀ i, s7[i]? = fs7 i :=
    ws_step 100 16 h6.1 h6.2 (w128_fn 56 16 0 hsrc hfsrc (by decide) (by decide)) (by decide)
  let fs8 := fWrite fs7 36 16 (fRead fs5 132)
  have h8 : s8.length = 148 ∧ ∀ i, s8[i]? = fs8 i :=
    ws_step 36 16 h7.1 h7.2 (w128_fn 132 16 0 h5.1 h5.2 (by decide) (by decide)) (by decide)
  let fs9 := fWrite fs8 68 8 (fRead (srcBs[·]?) 16)
  have h9 : s9.length = 148 ∧ ∀ i, s9[i]? = fs9 i :=
    ws_step 68 8 h8.1 h8.2 (w64_fn 16 hsrc hfsrc (by decide)) (by decide)
  let fs10 := fWrite fs9 20 16 (fRead fs8 116)
  have h10 : s10.length = 148 ∧ ∀ i, s10[i]? = fs10 i :=
    ws_step 20 16 h9.1 h9.2 (w128_fn 100 32 16 h8.1 h8.2 (by decide) (by decide)) (by decide)
  let fs11 := fWrite fs10 4 16 (fRead fs8 100)
  have h11 : s11.length = 148 ∧ ∀ i, s11[i]? = fs11 i :=
    ws_step 4 16 h10.1 h10.2 (w128_fn 100 32 0 h8.1 h8.2 (by decide) (by decide)) (by decide)
  let fd1 := fWrite (dstInit[·]?) 48 4 (fRead (srcBs[·]?) 48)
  have hd1 : d1.length = 112 ∧ ∀ i, d1[i]? = fd1 i :=
    ws_step 48 4 hdst (fun _ => rfl) (w32_fn 48 hsrc hfsrc (by decide)) (by decide)
  let fd2 := fWrite fd1 32 16 (fRead fs10 84)
  have hd2 : d2.length = 112 ∧ ∀ i, d2[i]? = fd2 i :=
    ws_step 32 16 hd1.1 hd1.2 (w128_fn 68 32 16 h10.1 h10.2 (by decide) (by decide)) (by decide)
  let fd3 := fWrite fd2 16 16 (fRead fs10 68)
  have hd3 : d3.length = 112 ∧ ∀ i, d3[i]? = fd3 i :=
    ws_step 16 16 hd2.1 hd2.2 (w128_fn 68 32 0 h10.1 h10.2 (by decide) (by decide)) (by decide)
  let fd4 := fWrite fd3 0 16 (fRead fs11 52)
  have hd4 : d4.length = 112 ∧ ∀ i, d4[i]? = fd4 i :=
    ws_step 0 16 hd3.1 hd3.2 (w128_fn 52 16 0 h11.1 h11.2 (by decide) (by decide)) (by decide)
  let fd5 := fWrite fd4 68 32 (fApp (fRead fs11 16) 16 (fRead fs11 32))
  have hd5 : d5.length = 112 ∧ ∀ i, d5[i]? = fd5 i :=
    ws_step 68 32 hd4.1 hd4.2
      (app_fn (w128_fn 16 16 0 h11.1 h11.2 (by decide) (by decide))
        (w128_fn 32 16 0 h11.1 h11.2 (by decide) (by decide))) (by decide)
  let fd6 := fWrite fd5 52 16 (fRead fs11 0)
  have hd6 : d6.length = 112 ∧ ∀ i, d6[i]? = fd6 i :=
    ws_step 52 16 hd5.1 hd5.2 (w128_fn 0 16 0 h11.1 h11.2 (by decide) (by decide)) (by decide)
  have hd7 : d7.length = 112 ∧ ∀ i, d7[i]? = fShuffle (srcBs[·]?) (stkBs[·]?) (dstInit[·]?) i :=
    ws_step 100 8 hd6.1 hd6.2
      (app_fn (w32_fn 48 h11.1 h11.2 (by decide)) (w32_fn 104 hsrc hfsrc (by decide))) (by decide)
  refine ⟨h11.1, List.ext_getElem ?_ fun i hi1 hi2 => Option.some.inj ?_⟩
  · simp [hd7.1, hs, hstk, hr, hdst]
  · rw [← List.getElem?_eq_getElem hi1, ← List.getElem?_eq_getElem hi2]
    have hi112 : i < 112 := by omega
    rw [hd7.2 i, fShuffle_eq _ _ _ hi112]
    have ht4 : (stkBs.take 4).length = 4 := List.length_take_of_le (by omega)
    dsimp only [fExpected, fApp, fRead]
    simp only [List.append_assoc, List.getElem?_append, hs, ht4, hr, srcBs, hps]
    by_cases h52 : i < 52
    · simp only [h52, ite_true, Nat.zero_add]
    · by_cases h56 : i - 52 < 4
      · simp only [h52, h56, ite_false, ite_true, Nat.zero_add, List.getElem?_take_of_lt h56]
      · by_cases h108 : i - 52 - 4 < 52
        · have c1 : ¬ (56 + (i - 52 - 4) < 52) := by omega
          have c2 : ¬ (56 + (i - 52 - 4) - 52 < 4) := by omega
          have c3 : 56 + (i - 52 - 4) - 52 - 4 < 52 := by omega
          simp only [h52, h56, h108, c1, c2, c3, ite_false, ite_true]
          exact congrArg (bsRecv[·]?) (by omega)
        · simp only [h52, h56, h108, ite_false, List.getElem?_drop]

/-! ## 2. `ChainEpochOwn -> ChainEpochPBOwn` Header Detach / Reattach Combinators -/

@[expose] def intoPbMapFn (link : ChainEpoch) : ChainEpochPB :=
  { send := some link.send.intoPb, recv := some link.recv.intoPb }

private def DirActive52 (block : BitVec 64 → Nat → SepProp)
    (ced : ChainEpochDirection) (p : BitVec 64) : SepProp :=
  SpqrByteVecOwn block p .full ced.next ∗
  SpqrByteVecOwn block (p + 0x18#64) .full ced.prev.data ∗
  ptsToU32 (p + 0x30#64) .full ced.ctr

private theorem relocatable_dirActive52 (block : BitVec 64 → Nat → SepProp)
    (ced : ChainEpochDirection) : Relocatable 52 (DirActive52 block ced) := by
  have hraw : Relocatable (24 + (24 + 4)) (fun p =>
      SpqrByteVecOwn block p .full ced.next ∗
        (SpqrByteVecOwn block (p + BitVec.ofNat 64 24) .full ced.prev.data ∗
          ptsToU32 (p + BitVec.ofNat 64 24 + BitVec.ofNat 64 24) .full ced.ctr)) :=
    (relocatable_spqrByteVecOwn block ced.next).seq
      ((relocatable_spqrByteVecOwn block ced.prev.data).seq
        (relocatable_ptsToU32 ced.ctr))
  refine Relocatable.congr (fun p _ => ?_) hraw
  unfold DirActive52
  rw [addr_add_nat_add p 24 24]
  exact ⟨Entails.rfl, Entails.rfl⟩

private theorem ptsTo_epoch112_eq (p : BitVec 64) {bsS padS bsR padR : List (BitVec 8)}
    (hbsS : bsS.length = 52) (hps : padS.length = 4)
    (hbsR : bsR.length = 52) (hpr : padR.length = 4) :
    (ptsTo p .full bsS ∗ ptsTo (p + 0x34#64) .full padS ∗
      ptsTo (p + 0x38#64) .full bsR ∗ ptsTo (p + 0x38#64 + 0x34#64) .full padR) =
    ptsTo p .full (bsS ++ padS ++ bsR ++ padR) := by
  rw [List.append_assoc, List.append_assoc,
    ptsTo_append (by simp [hbsS, hps, hbsR, hpr]), hbsS,
    show BitVec.ofNat 64 52 = 0x34#64 from rfl,
    ptsTo_append (by simp [hps, hbsR, hpr]), hps,
    show p + 0x34#64 + BitVec.ofNat 64 4 = p + 0x38#64 from addr_add_nat_add p 52 4,
    ptsTo_append (by simp [hbsR, hpr]), hbsR,
    show BitVec.ofNat 64 52 = 0x34#64 from rfl]

theorem epoch_intoPb_detach (block : BitVec 64 → Nat → SepProp)
    (src : BitVec 64) (ep : ChainEpoch) (hsrc : src.toNat + 112 ≤ 2 ^ 64) :
    ChainEpochOwn block src .full ep ⊢
      ∃ₛ (bsS padS bsR padR : List (BitVec 8)) (H : SepProp),
        ⌜bsS.length = 52 ∧ padS.length = 4 ∧ bsR.length = 52 ∧ padR.length = 4 ∧
          (∀ (dst : BitVec 64) (nPadS nPadR : List (BitVec 8)),
            dst.toNat + 112 ≤ 2 ^ 64 → nPadS.length = 4 → nPadR.length = 4 →
            (ptsTo dst .full (bsS ++ nPadS ++ bsR ++ nPadR) ∗ H) ⊢
              ChainEpochPBOwn block dst .full (intoPbMapFn ep))⌝ ∗
        ptsTo src .full (bsS ++ padS ++ bsR ++ padR) ∗ H := by
  unfold ChainEpochOwn ChainEpochDirOwn intoPbMapFn
  apply pure_sepConj_elim_left; intro _
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro padS
  rw [sepConj_comm, sepExists_sepConj_left]; apply sepExists_elim; intro padR
  have hrelS := relocatable_dirActive52 block ep.send src (by omega)
  have hrelR := relocatable_dirActive52 block ep.recv (src + 0x38#64)
    (add_ofNat_bound (n1 := 56) (n2 := 52) (by omega))
  refine Entails.trans (by unfold DirActive52; sep_cancel <;> omega :
      _ ⊢ ⌜padS.length = 4⌝ ∗ ⌜padR.length = 4⌝ ∗
          DirActive52 block ep.send src ∗ DirActive52 block ep.recv (src + 0x38#64) ∗
          ptsTo (src + 0x34#64) .full padS ∗ ptsTo (src + 0x38#64 + 0x34#64) .full padR) ?_
  apply pure_sepConj_elim_left; intro hps
  apply pure_sepConj_elim_left; intro hpr
  refine Entails.trans (sepConj_mono hrelS (sepConj_mono hrelR Entails.rfl)) ?_
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bsS
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro Hs
  rw [sepConj_comm, sepExists_sepConj_left, sepExists_sepConj_left]; apply sepExists_elim; intro bsR
  rw [sepExists_sepConj_left, sepExists_sepConj_left]; apply sepExists_elim; intro Hr
  let φS := bsS.length = 52 ∧
    ∀ dst : BitVec 64, dst.toNat + 52 ≤ 2 ^ 64 → (ptsTo dst .full bsS ∗ Hs) ⊢ DirActive52 block ep.send dst
  let φR := bsR.length = 52 ∧
    ∀ dst : BitVec 64, dst.toNat + 52 ≤ 2 ^ 64 → (ptsTo dst .full bsR ∗ Hr) ⊢ DirActive52 block ep.recv dst
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜φS⌝ ∗ ⌜φR⌝ ∗
        ((ptsTo src .full bsS ∗ ptsTo (src + 0x34#64) .full padS ∗
          ptsTo (src + 0x38#64) .full bsR ∗ ptsTo (src + 0x38#64 + 0x34#64) .full padR) ∗
          (Hs ∗ Hr))) ?_
  apply pure_sepConj_elim_left; rintro ⟨hbsS, hrecS⟩
  apply pure_sepConj_elim_left; rintro ⟨hbsR, hrecR⟩
  rw [ptsTo_epoch112_eq src hbsS hps hbsR hpr]
  apply Entails.trans _ (sepExists_intro _ bsS)
  apply Entails.trans _ (sepExists_intro _ padS)
  apply Entails.trans _ (sepExists_intro _ bsR)
  apply Entails.trans _ (sepExists_intro _ padR)
  apply Entails.trans _ (sepExists_intro _ (Hs ∗ Hr))
  refine pure_sepConj_intro_left ⟨hbsS, hps, hbsR, hpr, ?_⟩ Entails.rfl
  intro dst nPadS nPadR hdst hnps hnpr
  rw [← ptsTo_epoch112_eq dst hbsS hnps hbsR hnpr]
  have hdstR : (dst + 0x38#64).toNat + 56 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 56) (n2 := 56) hdst
  have hs_out := hrecS dst (by omega)
  have hr_out := hrecR (dst + 0x38#64) (by omega)
  unfold ChainEpochPBOwn OptEpochDirectionPBOwn EpochDirectionPBOwn ChainEpochDirection.intoPb
  unfold DirActive52 at hs_out hr_out
  refine pure_sepConj_intro_left hdst ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ((ptsTo dst .full bsS ∗ Hs) ∗ ptsTo (dst + 0x34#64) .full nPadS) ∗
        ((ptsTo (dst + 0x38#64) .full bsR ∗ Hr) ∗ ptsTo (dst + 0x38#64 + 0x34#64) .full nPadR)) ?_
  refine sepConj_mono ?_ ?_
  · refine Entails.trans (sepConj_mono hs_out Entails.rfl) ?_
    apply Entails.trans _ (sepExists_intro _ nPadS)
    exact pure_sepConj_intro_left ⟨by omega, hnps⟩ (by sep_cancel)
  · refine Entails.trans (sepConj_mono hr_out Entails.rfl) ?_
    apply Entails.trans _ (sepExists_intro _ nPadR)
    exact pure_sepConj_intro_left ⟨hdstR, hnpr⟩ (by sep_cancel)

theorem reaches_detach_epoch_intoPb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (block : BitVec 64 → Nat → SepProp)
    (src : BitVec 64) (ep : ChainEpoch) (hsrc : src.toNat + 112 ≤ 2 ^ 64)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ChainEpochOwn block src .full ep ∗ R)
    (hk : ∀ (bsS padS bsR padR : List (BitVec 8)) (H : SepProp),
      bsS.length = 52 → padS.length = 4 → bsR.length = 52 → padR.length = 4 →
      (∀ (dst : BitVec 64) (nPadS nPadR : List (BitVec 8)),
        dst.toNat + 112 ≤ 2 ^ 64 → nPadS.length = 4 → nPadR.length = 4 →
        (ptsTo dst .full (bsS ++ nPadS ++ bsR ++ nPadR) ∗ H) ⊢
          ChainEpochPBOwn block dst .full (intoPbMapFn ep)) →
      Reaches onExit pc ((ptsTo src .full (bsS ++ padS ++ bsR ++ padR) ∗ H) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre
    (Entails.trans hperm (sepConj_mono_left R (epoch_intoPb_detach block src ep hsrc))) ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro bsS
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro padS
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro bsR
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro padR
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro H
  let φ := bsS.length = 52 ∧ padS.length = 4 ∧ bsR.length = 52 ∧ padR.length = 4 ∧
    ∀ (dst : BitVec 64) (nPadS nPadR : List (BitVec 8)),
      dst.toNat + 112 ≤ 2 ^ 64 → nPadS.length = 4 → nPadR.length = 4 →
      (ptsTo dst .full (bsS ++ nPadS ++ bsR ++ nPadR) ∗ H) ⊢
        ChainEpochPBOwn block dst .full (intoPbMapFn ep)
  refine Reaches.mono_pre (by sep_perm :
    ((⌜φ⌝ ∗ ptsTo src .full (bsS ++ padS ++ bsR ++ padR) ∗ H) ∗ R) ⊢
      ⌜φ⌝ ∗ ((ptsTo src .full (bsS ++ padS ++ bsR ++ padR) ∗ H) ∗ R)) ?_
  apply Reaches.pure_left; rintro ⟨hs, hps, hr, hpr, hrec⟩
  exact hk bsS padS bsR padR H hs hps hr hpr hrec

end LibsignalBinary.Proofs.Spqr.ChainIntoPbPure
