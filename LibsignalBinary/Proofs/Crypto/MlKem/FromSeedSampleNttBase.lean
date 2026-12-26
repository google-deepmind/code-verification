/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec

/-!
# Shared `SampleNTT` Constants, Squeeze Buffers, & Matrix Bridges (`FromSeedSampleNttBase`)

Shared `.rodata` constant extraction, hardware `SHAKE-128` seed-lane identities, `168`-byte rate
unpacking / `504`-byte 3-block merge lemmas, and `3 × 3` transposed matrix representation bridges
for Track A (`+0x0044 .. +0x349c`) of `generate_keypair_compressed` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  MachineRegs SepProp SepPersistent Dfrac Reaches
  ptsTo ptsToUninit ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  sepConj_mono_left
)
open AtomSep.ObjLink (ObjDataAtom LinkPlacement RODataAtomLoaded roDataAtomLoaded_bounds)
open LibsignalBinary.Generated.Crypto (
  cst16_offbe0Atom cst16_offbf0Atom cst16_offc00Atom cst16_offc10Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  keccakRcAtom dualLane lane64_dualLane leBytes64_eq_unpackLane64 leBytes128_pack2x64
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  dup2x64 simdIns8 simdIns64 simdFneg2d
  lane64_dup2x64 lane64_simdIns64 lane64_simdFneg2d
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs (
  shake128InitState shake128InitState_getD keccakAbsorb_shake128_seed34
  keccakExtractRate_21_eq shake128BlockAt_eq_extract
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase (ext_lane64_all)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  roData_cst16_ptsTo dup_ctx_roData
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  poly32Bytes poly32Bytes_polyVec128_bytesToPoly16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  mlkemQ Poly Poly16 zeroPoly sampleNtt sampleMatrixWith bytesToPoly16
  parseRej12Candidates shake128FirstBlocks
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakF1600 keccakPermuteN keccakAbsorb keccakExtractRate unpackLane64
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane64 pack2x64 lane64_pack2x64 PolyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  RejSlotClampedInv packHalfwordsLE packHalfwordsLE_length packHalfwordsLE_replicate_zero
  sampleNttAt sampler_eq_sampleNttAt shake128FirstBlocks_three
)

/-! ## 1. `.rodata` Constant Values & Bounds Extraction (`cst16_offbe0 .. cst16_offc10`) -/

@[expose] def cstBe0Val : BitVec 128 := 0xffffffffffffffffffffffffff0000ff#128
@[expose] def cstBf0Val : BitVec 128 := 0x000000000000000000000000001f0100#128
@[expose] def cstC00Val : BitVec 128 := 0x000000000000000000000000001f0200#128
@[expose] def cstC10Val : BitVec 128 := 0x00000000000000030000000000000000#128

theorem cstBe0_bytes_eq : cst16_offbe0Atom.bytes = leBytes128 cstBe0Val := by decide +kernel
theorem cstBf0_bytes_eq : cst16_offbf0Atom.bytes = leBytes128 cstBf0Val := by decide +kernel
theorem cstC00_bytes_eq : cst16_offc00Atom.bytes = leBytes128 cstC00Val := by decide +kernel
theorem cstC10_bytes_eq : cst16_offc10Atom.bytes = leBytes128 cstC10Val := by decide +kernel

/-- Materialize a 16-byte `.rodata` constant along with its 16-byte alignment and VA bound
    from a persistent `ctx`. -/
theorem reaches_with_ro_cst16 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx Rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {atom : ObjDataAtom} {pl : LinkPlacement} {val : BitVec 128}
    (hctx : ctx ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl)
    (halign : Nat.max atom.align 1 = 16 := by decide +kernel)
    (hsz : atom.size = 16 := by decide +kernel)
    (hlen : atom.bytes.length = atom.size := by decide +kernel)
    (hval : atom.bytes = leBytes128 val := by decide +kernel)
    (hcont :
      (pl.atomAddr atom.id).toNat % 16 = 0 →
      (pl.atomAddr atom.id).toNat + 16 ≤ 2 ^ 64 →
      Reaches onExit pc
        (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded (leBytes128 val) ∗ Rest) post) :
    Reaches onExit pc (ctx ∗ Rest) post := by
  have hbnd : (ctx ∗ Rest) ⊢
      ⌜(pl.atomAddr atom.id).toNat % 16 = 0 ∧
        (pl.atomAddr atom.id).toNat + 16 ≤ 2 ^ 64⌝ := by
    refine (AtomSep.sepConj_elim_left ctx Rest).trans
      (hctx.trans ((roDataAtomLoaded_bounds atom pl).trans ?_))
    refine AtomSep.pure_elim fun ⟨ha, hb⟩ => ?_
    rw [halign] at ha; rw [hsz] at hb
    exact AtomSep.pure_intro ⟨ha, Nat.le_trans hb (by decide)⟩
  refine Reaches.assert_pure hbnd fun ⟨ha, hb⟩ => ?_
  have hpts : ctx ⊢ ptsTo (pl.atomAddr atom.id) .discarded (leBytes128 val) :=
    hctx.trans (roData_cst16_ptsTo hnorel hlen hval)
  refine Reaches.mono_pre (sepConj_mono_left Rest (dup_ctx_roData hpts)) ?_
  rw [show ((ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded (leBytes128 val)) ∗ Rest) =
      (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded (leBytes128 val) ∗ Rest) by sep_perm]
  exact hcont ha hb

theorem cstC10_ptsTo_split8 (addr : BitVec 64) :
    ptsTo addr .full (leBytes128 cstC10Val) =
      (ptsTo addr .full (leBytes64 0#64) ∗
       ptsTo (addr + 8#64) .full (leBytes64 3#64)) := by
  have hbytes : leBytes128 cstC10Val = leBytes64 0#64 ++ leBytes64 3#64 := by decide +kernel
  rw [hbytes, ptsTo_append (by decide), AtomSep.Pure.leBytes64_length]

/-! ## 2. Stack Frame Helpers & Constant Spills (`kpConstLowSlots`, `kpConstHighSlots`, `kpOuterRegs`) -/

theorem sp_off_bnd {sp : BitVec 64} (hsp_bnd : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (off len : Nat) (h : off + len ≤ 0x75b0) :
    (sp + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  by_cases hlen0 : len = 0
  · subst hlen0
    rw [Nat.add_zero]
    exact Nat.le_of_lt (sp + BitVec.ofNat 64 off).isLt
  · have hoff_lt : off < 2 ^ 64 := by omega
    have hbv : (BitVec.ofNat 64 off).toNat = off := Nat.mod_eq_of_lt hoff_lt
    rw [BitVec.toNat_add, hbv, Nat.mod_eq_of_lt (by omega)]
    omega

theorem uninit_split_at (base : BitVec 64) (off m n : Nat)
    (hb : m + n ≤ 2 ^ 64 := by decide) :
    ptsToUninit (base + BitVec.ofNat 64 off) (m + n) =
      (ptsToUninit (base + BitVec.ofNat 64 off) m ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + m)) n) := by
  rw [ptsToUninit_add hb, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem ptsTo_merge_at {base : BitVec 64} {off : Nat} {dq : Dfrac}
    {bs1 bs2 : List (BitVec 8)} (hb : bs1.length + bs2.length ≤ 2 ^ 64) :
    (ptsTo (base + BitVec.ofNat 64 off) dq bs1 ∗
     ptsTo (base + BitVec.ofNat 64 (off + bs1.length)) dq bs2) =
    ptsTo (base + BitVec.ofNat 64 off) dq (bs1 ++ bs2) := by
  rw [ptsTo_append hb, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem ptsTo_uninit_len {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n) :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr n :=
  hlen ▸ ptsTo_uninit_of_full addr bs

private theorem bupd_pair {P1 P2 Q1 Q2 : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  (AtomSep.sepConj_mono h1 h2).trans (AtomSep.bupd_sepConj Q1 Q2)

theorem word128OfBytesLE_readSlice_16 {bs : List (BitVec 8)} {off : Nat}
    (h : off + 16 ≤ bs.length) :
    word128OfBytesLE (AtomSep.Pure.readSlice bs off 16) 0 = word128OfBytesLE bs off := by
  have h1 : leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs off 16) 0) =
      (bs.drop off).take 16 := by
    dsimp only [AtomSep.Pure.readSlice]
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp; omega), List.drop_zero,
        List.take_take, Nat.min_self]
  have h2 : leBytes128 (word128OfBytesLE bs off) = (bs.drop off).take 16 :=
    AtomSep.Pure.leBytes128_word128OfBytesLE h
  have hc := congrArg (fun l => word128OfBytesLE l 0) (h1.trans h2.symm)
  rw [AtomSep.Pure.word128OfBytesLE_leBytes128, AtomSep.Pure.word128OfBytesLE_leBytes128] at hc
  exact hc

theorem leBytes128_pair_32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
      show (bs.drop 16).take 16 = bs.drop 16 by simp [h]]
  exact List.take_append_drop 16 bs

private theorem ext_lane64_2 {a b : BitVec 128}
    (h0 : lane64 a ⟨0, by decide⟩ = lane64 b ⟨0, by decide⟩)
    (h1 : lane64 a ⟨1, by decide⟩ = lane64 b ⟨1, by decide⟩) : a = b :=
  ext_lane64_all fun ⟨i, hi⟩ => by interval_cases i; exact h0; exact h1

private theorem word128_leBytes_split (w : BitVec 128) :
    leBytes128 w =
      leBytes64 (lane64 w ⟨0, by decide⟩) ++
      leBytes64 (lane64 w ⟨1, by decide⟩) := by
  have hw : w = pack2x64 (fun l =>
      if l.val = 0 then lane64 w ⟨0, by decide⟩ else lane64 w ⟨1, by decide⟩) :=
    ext_lane64_2
      (by rw [lane64_pack2x64]; rfl)
      (by rw [lane64_pack2x64]; rfl)
  conv_lhs => rw [hw, leBytes128_pack2x64]
  rw [← leBytes64_eq_unpackLane64, ← leBytes64_eq_unpackLane64]

theorem lane64_word128_0 {bs : List (BitVec 8)} (h : 16 ≤ bs.length) :
    lane64 (word128OfBytesLE bs 0) ⟨0, by decide⟩ = word64OfBytesLE bs 0 := by
  have heq : leBytes128 (word128OfBytesLE bs 0) = (bs.drop 0).take 16 :=
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
  have h64 : leBytes64 (lane64 (word128OfBytesLE bs 0) ⟨0, by decide⟩) =
      leBytes64 (word64OfBytesLE bs 0) := by
    have ht1 : (leBytes128 (word128OfBytesLE bs 0)).take 8 =
        leBytes64 (lane64 (word128OfBytesLE bs 0) ⟨0, by decide⟩) := by
      rw [word128_leBytes_split, List.take_left' (by simp)]
    rw [← ht1, heq, List.drop_zero, List.take_take, Nat.min_eq_left (by decide),
        AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
  exact congrArg (fun l => word64OfBytesLE l 0) h64 |> fun hc => by
    simpa [AtomSep.Pure.word64OfBytesLE_leBytes64] using hc

theorem lane64_word128_1 {bs : List (BitVec 8)} (h : 16 ≤ bs.length) :
    lane64 (word128OfBytesLE bs 0) ⟨1, by decide⟩ = word64OfBytesLE bs 8 := by
  have heq : leBytes128 (word128OfBytesLE bs 0) = (bs.drop 0).take 16 :=
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
  have h64 : leBytes64 (lane64 (word128OfBytesLE bs 0) ⟨1, by decide⟩) =
      leBytes64 (word64OfBytesLE bs 8) := by
    have hd1 : (leBytes128 (word128OfBytesLE bs 0)).drop 8 =
        leBytes64 (lane64 (word128OfBytesLE bs 0) ⟨1, by decide⟩) := by
      rw [word128_leBytes_split, List.drop_left' (by simp)]
    rw [← hd1, heq, List.drop_zero, List.drop_take,
        AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]
  exact congrArg (fun l => word64OfBytesLE l 0) h64 |> fun hc => by
    simpa [AtomSep.Pure.word64OfBytesLE_leBytes64] using hc

/-- Duplicated 64-bit `rho` lane `dup2x64 (word64OfBytesLE rho (8 * idx))` (`idx ∈ {0..3}`). -/
@[expose] def rhoDupVec (rho : List (BitVec 8)) (idx : Nat) : BitVec 128 :=
  dup2x64 (word64OfBytesLE rho (8 * idx))

/-- The `4 × 16`-byte duplicated `rho` vectors stored at `[sp + 0x0190 .. sp + 0x01d0)`. -/
@[expose] def rhoDupSlots (sp : BitVec 64) (rho : List (BitVec 8)) : SepProp :=
  ptsTo (sp + 0x0190#64) .full (leBytes128 (rhoDupVec rho 3)) ∗
  ptsTo (sp + 0x01a0#64) .full (leBytes128 (rhoDupVec rho 2)) ∗
  ptsTo (sp + 0x01b0#64) .full (leBytes128 (rhoDupVec rho 1)) ∗
  ptsTo (sp + 0x01c0#64) .full (leBytes128 (rhoDupVec rho 0))

/-- Read-only `SampleNTT` constant & pointer spills in `[sp + 0x0040 .. sp + 0x00a8)` (`0x68` B). -/
@[expose] def kpConstLowSlots (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x0040#64) .full (leBytes64 (sp + 0x4420#64)) ∗
  ptsTo (sp + 0x0048#64) .full (leBytes64 (sp + 0x6df8#64)) ∗
  ptsTo (sp + 0x0050#64) .full (leBytes128 cstC10Val) ∗
  ptsTo (sp + 0x0060#64) .full (leBytes128 cstC00Val) ∗
  ptsTo (sp + 0x0070#64) .full (leBytes128 cstBf0Val) ∗
  ptsToUninit (sp + 0x0080#64) 8 ∗
  ptsTo (sp + 0x0088#64) .full (leBytes64 ((sp + 0x6cf0#64) + 11#64)) ∗
  ptsTo (sp + 0x0090#64) .full (leBytes64 ((sp + 0x2730#64) + 11#64)) ∗
  ptsTo (sp + 0x0098#64) .full (leBytes64 (sp + 0x2c48#64)) ∗
  ptsTo (sp + 0x00a0#64) .full (leBytes64 (sp + 0x2838#64))

/-- Read-only `SampleNTT` constant & `rho` dup spills in `[sp + 0x0180 .. sp + 0x01d0)` (`0x50` B). -/
@[expose] def kpConstHighSlots (sp : BitVec 64) (rho : List (BitVec 8)) : SepProp :=
  ptsTo (sp + 0x0180#64) .full (leBytes128 cstBe0Val) ∗
  rhoDupSlots sp rho

theorem kpConstLowSlots_to_uninit (sp : BitVec 64) :
    kpConstLowSlots sp ⊢ |==> ptsToUninit (sp + 0x0040#64) 0x0068 := by
  unfold kpConstLowSlots
  have d40 := ptsTo_uninit_len (addr := sp + 0x0040#64) (bs := leBytes64 (sp + 0x4420#64)) (n := 8) rfl
  have d48 := ptsTo_uninit_len (addr := sp + 0x0048#64) (bs := leBytes64 (sp + 0x6df8#64)) (n := 8) rfl
  have d50 := ptsTo_uninit_len (addr := sp + 0x0050#64) (bs := leBytes128 cstC10Val) (n := 16) rfl
  have d60 := ptsTo_uninit_len (addr := sp + 0x0060#64) (bs := leBytes128 cstC00Val) (n := 16) rfl
  have d70 := ptsTo_uninit_len (addr := sp + 0x0070#64) (bs := leBytes128 cstBf0Val) (n := 16) rfl
  have d80 : ptsToUninit (sp + 0x0080#64) 8 ⊢ |==> ptsToUninit (sp + 0x0080#64) 8 := AtomSep.bupd_intro _
  have d88 := ptsTo_uninit_len (addr := sp + 0x0088#64) (bs := leBytes64 ((sp + 0x6cf0#64) + 11#64)) (n := 8) rfl
  have d90 := ptsTo_uninit_len (addr := sp + 0x0090#64) (bs := leBytes64 ((sp + 0x2730#64) + 11#64)) (n := 8) rfl
  have d98 := ptsTo_uninit_len (addr := sp + 0x0098#64) (bs := leBytes64 (sp + 0x2c48#64)) (n := 8) rfl
  have da0 := ptsTo_uninit_len (addr := sp + 0x00a0#64) (bs := leBytes64 (sp + 0x2838#64)) (n := 8) rfl
  have hcomb :
      ptsToUninit (sp + 0x0040#64) 0x0068 =
        (ptsToUninit (sp + 0x0040#64) 8 ∗ ptsToUninit (sp + 0x0048#64) 8 ∗
         ptsToUninit (sp + 0x0050#64) 16 ∗ ptsToUninit (sp + 0x0060#64) 16 ∗
         ptsToUninit (sp + 0x0070#64) 16 ∗ ptsToUninit (sp + 0x0080#64) 8 ∗
         ptsToUninit (sp + 0x0088#64) 8 ∗ ptsToUninit (sp + 0x0090#64) 8 ∗
         ptsToUninit (sp + 0x0098#64) 8 ∗ ptsToUninit (sp + 0x00a0#64) 8) := by
    rw [uninit_split_at sp 0x40 8 0x60, uninit_split_at sp 0x48 8 0x58,
        uninit_split_at sp 0x50 16 0x48, uninit_split_at sp 0x60 16 0x38,
        uninit_split_at sp 0x70 16 0x28, uninit_split_at sp 0x80 8 0x20,
        uninit_split_at sp 0x88 8 0x18, uninit_split_at sp 0x90 8 0x10,
        uninit_split_at sp 0x98 8 8]
  rw [hcomb]
  exact bupd_pair d40 (bupd_pair d48 (bupd_pair d50 (bupd_pair d60
    (bupd_pair d70 (bupd_pair d80 (bupd_pair d88 (bupd_pair d90 (bupd_pair d98 da0))))))))

theorem kpConstHighSlots_to_uninit (sp : BitVec 64) (rho : List (BitVec 8)) :
    kpConstHighSlots sp rho ⊢ |==> ptsToUninit (sp + 0x0180#64) 0x0050 := by
  unfold kpConstHighSlots rhoDupSlots
  have d0 := ptsTo_uninit_len (addr := sp + 0x0180#64) (bs := leBytes128 cstBe0Val) (n := 16) rfl
  have d1 := ptsTo_uninit_len (addr := sp + 0x0190#64) (bs := leBytes128 (rhoDupVec rho 3)) (n := 16) rfl
  have d2 := ptsTo_uninit_len (addr := sp + 0x01a0#64) (bs := leBytes128 (rhoDupVec rho 2)) (n := 16) rfl
  have d3 := ptsTo_uninit_len (addr := sp + 0x01b0#64) (bs := leBytes128 (rhoDupVec rho 1)) (n := 16) rfl
  have d4 := ptsTo_uninit_len (addr := sp + 0x01c0#64) (bs := leBytes128 (rhoDupVec rho 0)) (n := 16) rfl
  have hcomb :
      ptsToUninit (sp + 0x0180#64) 0x0050 =
        (ptsToUninit (sp + 0x0180#64) 16 ∗ ptsToUninit (sp + 0x0190#64) 16 ∗
         ptsToUninit (sp + 0x01a0#64) 16 ∗ ptsToUninit (sp + 0x01b0#64) 16 ∗
         ptsToUninit (sp + 0x01c0#64) 16) := by
    rw [uninit_split_at sp 0x180 16 0x40, uninit_split_at sp 0x190 16 0x30,
        uninit_split_at sp 0x1a0 16 0x20, uninit_split_at sp 0x1b0 16 16]
  rw [hcomb]
  exact bupd_pair d0 (bupd_pair d1 (bupd_pair d2 (bupd_pair d3 d4)))

/-- Live-in outer-loop register invariant at `+0x02d0` (`col ∈ {0, 1, 2}`). -/
@[expose] def kpOuterRegs (rb : MachineRegs) (pl : LinkPlacement)
    (sp : BitVec 64) (col : BitVec 64) : MachineRegs :=
  { rb with
    sp := sp
    x1 := col
    x19 := (sp + 0x6cf0#64) + 11#64
    x20 := sp + 0x6df8#64
    x21 := sp + 0x7190#64
    x23 := 544#64
    x24 := sp + 0x4410#64
    x25 := 256#64
    x26 := sp + 0x2110#64
    x27 := sp + 0x6cf0#64
    x28 := pl.atomAddr keccakRcAtom.id
    x29 := sp + 0x7550#64 }

/-! ## 3. Hardware `SHAKE-128` Seed-Lane Identities (`KP#0` & `KP#1` Entry) -/

@[expose] def shake128Seed3 (rho : List (BitVec 8)) (c r : Nat) : List (BitVec 8) :=
  rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 r]

theorem hw_rho_dual (rho : List (BitVec 8)) (b0 b1 b2 b3 : BitVec 8) {k : Nat} (hk : k < 4) :
    rhoDupVec rho k =
      dualLane (shake128InitState rho b0 b1) (shake128InitState rho b2 b3) k := by
  unfold rhoDupVec
  exact ext_lane64_2
    (by rw [lane64_dup2x64, lane64_dualLane, shake128InitState_getD rho b0 b1 (by omega : k < 25)]; simp [hk])
    (by rw [lane64_dup2x64, lane64_dualLane, shake128InitState_getD rho b2 b3 (by omega : k < 25)]; simp [hk])

theorem hw_fneg_zero_dual (rho : List (BitVec 8)) (b0 b1 b2 b3 : BitVec 8) :
    simdFneg2d 0#128 =
      dualLane (shake128InitState rho b0 b1) (shake128InitState rho b2 b3) 20 :=
  ext_lane64_2
    (by rw [lane64_simdFneg2d, lane64_dualLane, shake128InitState_getD rho b0 b1 (by decide : 20 < 25)]; simp only [show ¬ (20 < 4) by decide, show (20 : Nat) ≠ 4 by decide, ↓reduceIte]; decide)
    (by rw [lane64_simdFneg2d, lane64_dualLane, shake128InitState_getD rho b2 b3 (by decide : 20 < 25)]; simp only [show ¬ ((⟨1, by decide⟩ : Fin 2).val = 0) by decide, show ¬ (20 < 4) by decide, show (20 : Nat) ≠ 4 by decide, ↓reduceIte]; decide)

theorem hw_zero_dual (rho : List (BitVec 8)) (b0 b1 b2 b3 : BitVec 8)
    {k : Nat} (hk4 : ¬ k < 4) (hne4 : k ≠ 4) (hne20 : k ≠ 20) (hk25 : k < 25) :
    (0#128 : BitVec 128) =
      dualLane (shake128InitState rho b0 b1) (shake128InitState rho b2 b3) k :=
  ext_lane64_2
    (by rw [lane64_dualLane, shake128InitState_getD rho b0 b1 hk25]; simp [hk4, hne4, hne20, lane64])
    (by rw [lane64_dualLane, shake128InitState_getD rho b2 b3 hk25]; simp [hk4, hne4, hne20, lane64])

private theorem simdIns8_zero_0 : ∀ b : BitVec 8,
    simdIns8 0#128 0 b = b.zeroExtend 128 := by
  decide +kernel

theorem hw_lane4_pair01 (rho : List (BitVec 8)) {c : Nat} (hc : c < 256) :
    let v2 := simdIns8 0#128 0 ((BitVec.ofNat 64 c).truncate 8)
    let v0_1f := 0x001f001f001f001f001f001f001f001f#128
    let v3a := (cstBe0Val &&& v2) ||| (~~~cstBe0Val &&& v0_1f)
    let v1a := (cstBe0Val &&& v2) ||| (~~~cstBe0Val &&& cstBf0Val)
    simdIns64 v3a 1 (lane64 v1a ⟨0, by decide⟩) =
      dualLane
        (shake128InitState rho (BitVec.ofNat 8 c) 0#8)
        (shake128InitState rho (BitVec.ofNat 8 c) 1#8) 4 := by
  intro v2 v0_1f v3a v1a
  have htrunc : (BitVec.ofNat 64 c).truncate 8 = BitVec.ofNat 8 c := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  have hv2 : v2 = BitVec.zeroExtend 128 (BitVec.ofNat 8 c) := by
    dsimp only [v2]; rw [htrunc, simdIns8_zero_0]
  refine ext_lane64_2 ?_ ?_
  · rw [lane64_simdIns64, lane64_dualLane,
        shake128InitState_getD rho (BitVec.ofNat 8 c) 0#8 (by decide : 4 < 25)]
    simp only [show ¬ ((⟨0, by decide⟩ : Fin 2).val = 1) by decide,
      show ¬ (4 < 4) by decide, ↓reduceIte]
    dsimp only [v3a, cstBe0Val, v0_1f]
    rw [hv2]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rcases k with
      _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | k64 <;>
      first | omega | simp [lane64, BitVec.zeroExtend]
  · rw [lane64_simdIns64, lane64_dualLane,
        shake128InitState_getD rho (BitVec.ofNat 8 c) 1#8 (by decide : 4 < 25)]
    simp only [show ¬ (4 < 4) by decide, ↓reduceIte]
    dsimp only [v1a, cstBe0Val, cstBf0Val]
    rw [hv2]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rcases k with
      _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | k64 <;>
      first | omega | simp [lane64, BitVec.zeroExtend]

theorem hw_lane4_pair22 (rho : List (BitVec 8)) {c : Nat} (hc : c < 256) :
    let v2 := simdIns8 0#128 0 ((BitVec.ofNat 64 c).truncate 8)
    let v0a := (cstBe0Val &&& v2) ||| (~~~cstBe0Val &&& cstC00Val)
    dup2x64 (lane64 v0a ⟨0, by decide⟩) =
      dualLane
        (shake128InitState rho (BitVec.ofNat 8 c) 2#8)
        (shake128InitState rho (BitVec.ofNat 8 c) 2#8) 4 := by
  intro v2 v0a
  have htrunc : (BitVec.ofNat 64 c).truncate 8 = BitVec.ofNat 8 c := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  have hv2 : v2 = BitVec.zeroExtend 128 (BitVec.ofNat 8 c) := by
    dsimp only [v2]; rw [htrunc, simdIns8_zero_0]
  have hl0 : lane64 v0a ⟨0, by decide⟩ =
      (BitVec.ofNat 8 c).zeroExtend 64 ||| ((2#8 : BitVec 8).zeroExtend 64 <<< 8) |||
        0x00000000001f0000#64 := by
    dsimp only [v0a, cstBe0Val, cstC00Val]
    rw [hv2]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rcases k with
      _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | k64 <;>
      first | omega | simp [lane64, BitVec.zeroExtend]
  exact ext_lane64_2
    (by rw [lane64_dup2x64, lane64_dualLane, hl0, shake128InitState_getD _ _ _ (by decide : 4 < 25)]; rfl)
    (by rw [lane64_dup2x64, lane64_dualLane, hl0, shake128InitState_getD _ _ _ (by decide : 4 < 25)]; rfl)

theorem hw_lane5_pair22 (rho : List (BitVec 8)) {c : Nat} (hc : c < 256) :
    let v2 := simdIns8 0#128 0 ((BitVec.ofNat 64 c).truncate 8)
    let v0a := (cstBe0Val &&& v2) ||| (~~~cstBe0Val &&& cstC00Val)
    dup2x64 (lane64 v0a ⟨1, by decide⟩) =
      dualLane
        (shake128InitState rho (BitVec.ofNat 8 c) 2#8)
        (shake128InitState rho (BitVec.ofNat 8 c) 2#8) 5 := by
  intro v2 v0a
  have htrunc : (BitVec.ofNat 64 c).truncate 8 = BitVec.ofNat 8 c := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  have hv2 : v2 = BitVec.zeroExtend 128 (BitVec.ofNat 8 c) := by
    dsimp only [v2]; rw [htrunc, simdIns8_zero_0]
  have hl1 : lane64 v0a ⟨1, by decide⟩ = 0#64 := by
    dsimp only [v0a, cstBe0Val, cstC00Val]
    rw [hv2]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rcases k with
      _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | k64 <;>
      first | omega | simp [lane64, BitVec.zeroExtend]
  exact ext_lane64_2
    (by rw [lane64_dup2x64, lane64_dualLane, hl1, shake128InitState_getD _ _ _ (by decide : 5 < 25)]; rfl)
    (by rw [lane64_dup2x64, lane64_dualLane, hl1, shake128InitState_getD _ _ _ (by decide : 5 < 25)]; rfl)

/-! ## 4. `168`-Byte Rate Unpacking & `504`-Byte 3-Block Squeeze Merge -/

/-- `10 × 16`-byte + `1 × 8`-byte `ptsToUninit` decomposition of a `168`-byte rate block. -/
@[expose] def rate168Uninit (base : BitVec 64) : SepProp :=
  ptsToUninit base 16 ∗
  ptsToUninit (base + 16#64) 16 ∗
  ptsToUninit (base + 32#64) 16 ∗
  ptsToUninit (base + 48#64) 16 ∗
  ptsToUninit (base + 64#64) 16 ∗
  ptsToUninit (base + 80#64) 16 ∗
  ptsToUninit (base + 96#64) 16 ∗
  ptsToUninit (base + 112#64) 16 ∗
  ptsToUninit (base + 128#64) 16 ∗
  ptsToUninit (base + 144#64) 16 ∗
  ptsToUninit (base + 160#64) 8

theorem ptsToUninit_168_eq_rate168Uninit (base : BitVec 64) :
    ptsToUninit base 168 = rate168Uninit base := by
  unfold rate168Uninit
  conv_lhs =>
    rw [← BitVec.add_zero base, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
        uninit_split_at base 0 16 152, uninit_split_at base 16 16 136,
        uninit_split_at base 32 16 120, uninit_split_at base 48 16 104,
        uninit_split_at base 64 16 88, uninit_split_at base 80 16 72,
        uninit_split_at base 96 16 56, uninit_split_at base 112 16 40,
        uninit_split_at base 128 16 24, uninit_split_at base 144 16 8]
  simp only [Nat.reduceAdd, BitVec.add_zero]

theorem keccakExtractRate_21_len (s : KeccakState) :
    (keccakExtractRate 21 s).length = 168 := by
  rw [keccakExtractRate_21_eq]
  have hl : ∀ w : BitVec 64, (unpackLane64 w).length = 8 := by
    intro w; rw [← leBytes64_eq_unpackLane64]; exact AtomSep.Pure.leBytes64_length w
  simp [hl]

theorem rate168Slots_eq_extract (base : BitVec 64) (s : KeccakState) :
    (ptsTo base .full (unpackLane64 (s.getD 0 0#64) ++ unpackLane64 (s.getD 1 0#64)) ∗
     ptsTo (base + 16#64) .full (unpackLane64 (s.getD 2 0#64) ++ unpackLane64 (s.getD 3 0#64)) ∗
     ptsTo (base + 32#64) .full (unpackLane64 (s.getD 4 0#64) ++ unpackLane64 (s.getD 5 0#64)) ∗
     ptsTo (base + 48#64) .full (unpackLane64 (s.getD 6 0#64) ++ unpackLane64 (s.getD 7 0#64)) ∗
     ptsTo (base + 64#64) .full (unpackLane64 (s.getD 8 0#64) ++ unpackLane64 (s.getD 9 0#64)) ∗
     ptsTo (base + 80#64) .full (unpackLane64 (s.getD 10 0#64) ++ unpackLane64 (s.getD 11 0#64)) ∗
     ptsTo (base + 96#64) .full (unpackLane64 (s.getD 12 0#64) ++ unpackLane64 (s.getD 13 0#64)) ∗
     ptsTo (base + 112#64) .full (unpackLane64 (s.getD 14 0#64) ++ unpackLane64 (s.getD 15 0#64)) ∗
     ptsTo (base + 128#64) .full (unpackLane64 (s.getD 16 0#64) ++ unpackLane64 (s.getD 17 0#64)) ∗
     ptsTo (base + 144#64) .full (unpackLane64 (s.getD 18 0#64) ++ unpackLane64 (s.getD 19 0#64)) ∗
     ptsTo (base + 160#64) .full (unpackLane64 (s.getD 20 0#64))) =
    ptsTo base .full (keccakExtractRate 21 s) := by
  have hlen8 : ∀ w : BitVec 64, (unpackLane64 w).length = 8 := by
    intro w; rw [← leBytes64_eq_unpackLane64]; exact AtomSep.Pure.leBytes64_length w
  let p0 := unpackLane64 (s.getD 0 0#64) ++ unpackLane64 (s.getD 1 0#64)
  let p1 := unpackLane64 (s.getD 2 0#64) ++ unpackLane64 (s.getD 3 0#64)
  let p2 := unpackLane64 (s.getD 4 0#64) ++ unpackLane64 (s.getD 5 0#64)
  let p3 := unpackLane64 (s.getD 6 0#64) ++ unpackLane64 (s.getD 7 0#64)
  let p4 := unpackLane64 (s.getD 8 0#64) ++ unpackLane64 (s.getD 9 0#64)
  let p5 := unpackLane64 (s.getD 10 0#64) ++ unpackLane64 (s.getD 11 0#64)
  let p6 := unpackLane64 (s.getD 12 0#64) ++ unpackLane64 (s.getD 13 0#64)
  let p7 := unpackLane64 (s.getD 14 0#64) ++ unpackLane64 (s.getD 15 0#64)
  let p8 := unpackLane64 (s.getD 16 0#64) ++ unpackLane64 (s.getD 17 0#64)
  let p9 := unpackLane64 (s.getD 18 0#64) ++ unpackLane64 (s.getD 19 0#64)
  let p10 := unpackLane64 (s.getD 20 0#64)
  change (ptsTo base .full p0 ∗ ptsTo (base + 16#64) .full p1 ∗
          ptsTo (base + 32#64) .full p2 ∗ ptsTo (base + 48#64) .full p3 ∗
          ptsTo (base + 64#64) .full p4 ∗ ptsTo (base + 80#64) .full p5 ∗
          ptsTo (base + 96#64) .full p6 ∗ ptsTo (base + 112#64) .full p7 ∗
          ptsTo (base + 128#64) .full p8 ∗ ptsTo (base + 144#64) .full p9 ∗
          ptsTo (base + 160#64) .full p10) = _
  have m9 : (ptsTo (base + 144#64) .full p9 ∗ ptsTo (base + 160#64) .full p10) =
      ptsTo (base + 144#64) .full (p9 ++ p10) := by
    have h := ptsTo_merge_at (base := base) (off := 144) (dq := .full) (bs1 := p9) (bs2 := p10)
      (by simp [p9, p10, hlen8])
    simpa [p9, hlen8] using h
  have m8 : (ptsTo (base + 128#64) .full p8 ∗ ptsTo (base + 144#64) .full (p9 ++ p10)) =
      ptsTo (base + 128#64) .full (p8 ++ (p9 ++ p10)) := by
    have h := ptsTo_merge_at (base := base) (off := 128) (dq := .full) (bs1 := p8)
      (bs2 := p9 ++ p10) (by simp [p8, p9, p10, hlen8])
    simpa [p8, hlen8] using h
  have m7 : (ptsTo (base + 112#64) .full p7 ∗ ptsTo (base + 128#64) .full (p8 ++ (p9 ++ p10))) =
      ptsTo (base + 112#64) .full (p7 ++ (p8 ++ (p9 ++ p10))) := by
    have h := ptsTo_merge_at (base := base) (off := 112) (dq := .full) (bs1 := p7)
      (bs2 := p8 ++ (p9 ++ p10)) (by simp [p7, p8, p9, p10, hlen8])
    simpa [p7, hlen8] using h
  have m6 : (ptsTo (base + 96#64) .full p6 ∗ ptsTo (base + 112#64) .full (p7 ++ (p8 ++ (p9 ++ p10)))) =
      ptsTo (base + 96#64) .full (p6 ++ (p7 ++ (p8 ++ (p9 ++ p10)))) := by
    have h := ptsTo_merge_at (base := base) (off := 96) (dq := .full) (bs1 := p6)
      (bs2 := p7 ++ (p8 ++ (p9 ++ p10))) (by simp [p6, p7, p8, p9, p10, hlen8])
    simpa [p6, hlen8] using h
  have m5 : (ptsTo (base + 80#64) .full p5 ∗ ptsTo (base + 96#64) .full (p6 ++ (p7 ++ (p8 ++ (p9 ++ p10))))) =
      ptsTo (base + 80#64) .full (p5 ++ (p6 ++ (p7 ++ (p8 ++ (p9 ++ p10))))) := by
    have h := ptsTo_merge_at (base := base) (off := 80) (dq := .full) (bs1 := p5)
      (bs2 := p6 ++ (p7 ++ (p8 ++ (p9 ++ p10)))) (by simp [p5, p6, p7, p8, p9, p10, hlen8])
    simpa [p5, hlen8] using h
  have m4 : (ptsTo (base + 64#64) .full p4 ∗ ptsTo (base + 80#64) .full (p5 ++ (p6 ++ (p7 ++ (p8 ++ (p9 ++ p10)))))) =
      ptsTo (base + 64#64) .full (p4 ++ (p5 ++ (p6 ++ (p7 ++ (p8 ++ (p9 ++ p10)))))) := by
    have h := ptsTo_merge_at (base := base) (off := 64) (dq := .full) (bs1 := p4)
      (bs2 := p5 ++ (p6 ++ (p7 ++ (p8 ++ (p9 ++ p10))))) (by simp [p4, p5, p6, p7, p8, p9, p10, hlen8])
    simpa [p4, hlen8] using h
  have m3 : (ptsTo (base + 48#64) .full p3 ∗ ptsTo (base + 64#64) .full (p4 ++ (p5 ++ (p6 ++ (p7 ++ (p8 ++ (p9 ++ p10))))))) =
      ptsTo (base + 48#64) .full (p3 ++ (p4 ++ (p5 ++ (p6 ++ (p7 ++ (p8 ++ (p9 ++ p10))))))) := by
    have h := ptsTo_merge_at (base := base) (off := 48) (dq := .full) (bs1 := p3)
      (bs2 := p4 ++ (p5 ++ (p6 ++ (p7 ++ (p8 ++ (p9 ++ p10)))))) (by simp [p3, p4, p5, p6, p7, p8, p9, p10, hlen8])
    simpa [p3, hlen8] using h
  have m2 : (ptsTo (base + 32#64) .full p2 ∗ ptsTo (base + 48#64) .full (p3 ++ (p4 ++ (p5 ++ (p6 ++ (p7 ++ (p8 ++ (p9 ++ p10)))))))) =
      ptsTo (base + 32#64) .full (p2 ++ (p3 ++ (p4 ++ (p5 ++ (p6 ++ (p7 ++ (p8 ++ (p9 ++ p10)))))))) := by
    have h := ptsTo_merge_at (base := base) (off := 32) (dq := .full) (bs1 := p2)
      (bs2 := p3 ++ (p4 ++ (p5 ++ (p6 ++ (p7 ++ (p8 ++ (p9 ++ p10))))))) (by simp [p2, p3, p4, p5, p6, p7, p8, p9, p10, hlen8])
    simpa [p2, hlen8] using h
  have m1 : (ptsTo (base + 16#64) .full p1 ∗ ptsTo (base + 32#64) .full (p2 ++ (p3 ++ (p4 ++ (p5 ++ (p6 ++ (p7 ++ (p8 ++ (p9 ++ p10))))))))) =
      ptsTo (base + 16#64) .full (p1 ++ (p2 ++ (p3 ++ (p4 ++ (p5 ++ (p6 ++ (p7 ++ (p8 ++ (p9 ++ p10))))))))) := by
    have h := ptsTo_merge_at (base := base) (off := 16) (dq := .full) (bs1 := p1)
      (bs2 := p2 ++ (p3 ++ (p4 ++ (p5 ++ (p6 ++ (p7 ++ (p8 ++ (p9 ++ p10)))))))) (by simp [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, hlen8])
    simpa [p1, hlen8] using h
  have m0 : (ptsTo base .full p0 ∗ ptsTo (base + 16#64) .full (p1 ++ (p2 ++ (p3 ++ (p4 ++ (p5 ++ (p6 ++ (p7 ++ (p8 ++ (p9 ++ p10)))))))))) =
      ptsTo base .full (p0 ++ (p1 ++ (p2 ++ (p3 ++ (p4 ++ (p5 ++ (p6 ++ (p7 ++ (p8 ++ (p9 ++ p10)))))))))) := by
    have h := ptsTo_merge_at (base := base) (off := 0) (dq := .full) (bs1 := p0)
      (bs2 := p1 ++ (p2 ++ (p3 ++ (p4 ++ (p5 ++ (p6 ++ (p7 ++ (p8 ++ (p9 ++ p10))))))))) (by simp [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, hlen8])
    simpa [p0, hlen8] using h
  rw [m9, m8, m7, m6, m5, m4, m3, m2, m1, m0, keccakExtractRate_21_eq]
  dsimp only [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10]
  simp only [List.append_assoc]

theorem init504_merge_blocks (base : BitVec 64) {rho : List (BitVec 8)}
    (hrho : rho.length = 32) (b0 b1 : BitVec 8) :
    let s1 := keccakF1600 (shake128InitState rho b0 b1)
    let s2 := keccakF1600 s1
    let s3 := keccakF1600 s2
    (ptsTo base .full (keccakExtractRate 21 s1) ∗
     ptsTo (base + 168#64) .full (keccakExtractRate 21 s2) ∗
     ptsTo (base + 336#64) .full (keccakExtractRate 21 s3)) =
    ptsTo base .full (shake128FirstBlocks (rho ++ [b0, b1]) 3) := by
  intro s1 s2 s3
  have habs : keccakAbsorb 21 0x1f#8 (rho ++ [b0, b1]) = s1 :=
    keccakAbsorb_shake128_seed34 hrho b0 b1
  rw [shake128FirstBlocks_three,
      shake128BlockAt_eq_extract _ 0,
      shake128BlockAt_eq_extract _ 1,
      shake128BlockAt_eq_extract _ 2,
      habs]
  have hp0 : keccakPermuteN 0 s1 = s1 := rfl
  have hp1 : keccakPermuteN 1 s1 = s2 := rfl
  have hp2 : keccakPermuteN 2 s1 = s3 := rfl
  rw [hp0, hp1, hp2]
  have m12 : (ptsTo (base + 168#64) .full (keccakExtractRate 21 s2) ∗
              ptsTo (base + 336#64) .full (keccakExtractRate 21 s3)) =
      ptsTo (base + 168#64) .full (keccakExtractRate 21 s2 ++ keccakExtractRate 21 s3) := by
    have h := ptsTo_merge_at (base := base) (off := 168) (dq := .full)
      (bs1 := keccakExtractRate 21 s2) (bs2 := keccakExtractRate 21 s3)
      (by simp [keccakExtractRate_21_len])
    simpa [keccakExtractRate_21_len] using h
  have m012 : (ptsTo base .full (keccakExtractRate 21 s1) ∗
               ptsTo (base + 168#64) .full (keccakExtractRate 21 s2 ++ keccakExtractRate 21 s3)) =
      ptsTo base .full (keccakExtractRate 21 s1 ++ (keccakExtractRate 21 s2 ++ keccakExtractRate 21 s3)) := by
    have h := ptsTo_merge_at (base := base) (off := 0) (dq := .full)
      (bs1 := keccakExtractRate 21 s1)
      (bs2 := keccakExtractRate 21 s2 ++ keccakExtractRate 21 s3)
      (by simp [keccakExtractRate_21_len])
    simpa [keccakExtractRate_21_len] using h
  rw [m12, m012, List.append_assoc]

/-! ## 5. `3 × 3` Transposed Matrix Polynomial Bridges (`sampleMatrixWith sampleNtt 3 rho true`) -/

@[expose] def zeroPoly16 : Poly16 := Array.replicate 256 0#16

theorem poly32Bytes_zeroPoly16 :
    poly32Bytes (PolyVec128 zeroPoly16) = List.replicate 512 0#8 := by
  decide +kernel

theorem packHalfwordsLE_zero_272 :
    List.replicate 544 (0#8 : BitVec 8) = packHalfwordsLE (List.replicate 272 0#16) :=
  (packHalfwordsLE_replicate_zero 272).symm

private theorem mem_parseRej12Candidates_lt {bs : List (BitVec 8)} {x : Nat}
    (hx : x ∈ parseRej12Candidates bs) : x < 3329 := by
  unfold parseRej12Candidates at hx
  rw [List.mem_flatten] at hx
  rcases hx with ⟨l, hl, hxl⟩
  rw [List.mem_map] at hl
  rcases hl with ⟨t, _, rfl⟩
  rw [List.mem_append] at hxl
  have hq : mlkemQ = 3329 := rfl
  rcases hxl with h1 | h2
  · split at h1
    · simp only [List.mem_singleton] at h1; omega
    · simp at h1
  · split at h2
    · simp only [List.mem_singleton] at h2; omega
    · simp at h2

private theorem toInt_ofNat16_of_lt_3329 {v : Nat} (hv : v < 3329) :
    (BitVec.ofNat 16 v).toInt = (v : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have htn : (BitVec.ofNat 16 v).toNat = v := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [htn]
  simp only [show 2 * v < 2 ^ 16 by omega, ↓reduceIte]

theorem sampleMatrixWith_getD_3_true {rho : List (BitVec 8)} (hrho : rho.length = 32)
    {r c : Nat} (hr : r < 3) (hc : c < 3) :
    ((sampleMatrixWith sampleNtt 3 rho true).getD r #[]).getD c zeroPoly =
      sampleNtt (shake128Seed3 rho c r) := by
  unfold sampleMatrixWith shake128Seed3
  have htake : rho.take 32 = rho := List.take_of_length_le (by omega)
  simp [Array.getD, hr, hc, htake]

/-- When a `544`-B slot satisfies `RejSlotClampedInv` with `sampled = 256` after `extra + 3`
    blocks of `SHAKE-128(ρ || [c, r])`, its `512`-B prefix equals `poly32Bytes (PolyVec128 p16)`
    and `p16` satisfies `PolyBounded16 3328` and `PolyRepresents` for `(r, c)` of
    `sampleMatrixWith sampleNtt 3 rho true`. -/
theorem sampleMatrixPoly3_of_clamped256 {rho : List (BitVec 8)} (hrho : rho.length = 32)
    {r c extra : Nat} (hr : r < 3) (hc : c < 3) {hws : List (BitVec 16)}
    (hinv : RejSlotClampedInv
      (parseRej12Candidates (shake128FirstBlocks (shake128Seed3 rho c r) (extra + 3))) 256 hws) :
    let pBytes := (packHalfwordsLE hws).take 512
    let p16 := bytesToPoly16 pBytes
    let matPoly := ((sampleMatrixWith sampleNtt 3 rho true).getD r #[]).getD c zeroPoly
    pBytes = poly32Bytes (PolyVec128 p16) ∧
      PolyBounded16 3328 p16 ∧
      PolyRepresents p16 matPoly := by
  intro pBytes p16 matPoly
  have hcge : 256 ≤ (parseRej12Candidates
      (shake128FirstBlocks (shake128Seed3 rho c r) (extra + 3))).length :=
    (hinv.eq256_iff).mp rfl
  have hplen : pBytes.length = 512 := by
    dsimp only [pBytes]
    rw [List.length_take, packHalfwordsLE_length, hinv.1.1]
    omega
  have hp32 : pBytes = poly32Bytes (PolyVec128 p16) :=
    (poly32Bytes_polyVec128_bytesToPoly16 hplen).symm
  have hmat : matPoly = sampleNttAt (shake128Seed3 rho c r) extra := by
    dsimp only [matPoly]
    rw [sampleMatrixWith_getD_3_true hrho hr hc]
    exact sampler_eq_sampleNttAt (fun s hs => by simp [sampleNtt, hs, sampleNttAt]) hcge
  have hb2p : p16 = matPoly.map (BitVec.ofNat 16 ·) := by
    dsimp only [p16]
    rw [hmat]
    exact hinv.bytesToPoly16_take512 rfl
  have hsz_mat : matPoly.size = 256 := by
    rw [hmat]; unfold sampleNttAt
    simp [List.length_take, Nat.min_eq_left hcge]
  have hsz_p : p16.size = 256 := by
    rw [hb2p, Array.size_map, hsz_mat]
  have hcoeff : ∀ k < 256,
      matPoly.getD k 0 < 3329 ∧
        p16.getD k 0#16 = BitVec.ofNat 16 (matPoly.getD k 0) := by
    intro k hk
    have hlt_s : k < (sampleNttAt (shake128Seed3 rho c r) extra).size := by
      rw [← hmat]; omega
    have hmem_arr : (sampleNttAt (shake128Seed3 rho c r) extra)[k]'hlt_s ∈
        (parseRej12Candidates (shake128FirstBlocks (shake128Seed3 rho c r) (extra + 3))).take 256 := by
      have hm := Array.getElem_mem_toList hlt_s
      simpa [sampleNttAt] using hm
    have hmem_cands : (sampleNttAt (shake128Seed3 rho c r) extra)[k]'hlt_s ∈
        parseRej12Candidates (shake128FirstBlocks (shake128Seed3 rho c r) (extra + 3)) :=
      List.mem_of_mem_take hmem_arr
    have hlt_q : (sampleNttAt (shake128Seed3 rho c r) extra)[k]'hlt_s < 3329 :=
      mem_parseRej12Candidates_lt hmem_cands
    have hgd_mat : matPoly.getD k 0 = (sampleNttAt (shake128Seed3 rho c r) extra)[k]'hlt_s := by
      simp [hmat, Array.getD, hlt_s]
    have hgd_p : p16.getD k 0#16 =
        BitVec.ofNat 16 ((sampleNttAt (shake128Seed3 rho c r) extra)[k]'hlt_s) := by
      rw [hb2p]
      simp [hmat, Array.getD, hlt_s]
    rw [hgd_mat, hgd_p]
    exact ⟨hlt_q, rfl⟩
  refine ⟨hp32, ⟨hsz_p, ?_⟩, ⟨hsz_p, ?_⟩⟩
  · intro k hk
    obtain ⟨hlt_q, hpk⟩ := hcoeff k hk
    rw [hpk, toInt_ofNat16_of_lt_3329 hlt_q]
    omega
  · intro k hk
    obtain ⟨hlt_q, hpk⟩ := hcoeff k hk
    rw [hpk, toInt_ofNat16_of_lt_3329 hlt_q]

/-- `n` consecutive `16`-byte `leBytes128` stack slots starting at `base + startOff`. -/
@[expose] def genSlots16 (base : BitVec 64) (startOff : Nat) (f : Nat → BitVec 128) : Nat → SepProp
  | 0 => AtomSep.emp
  | n + 1 =>
    ptsTo (base + BitVec.ofNat 64 startOff) .full (leBytes128 (f 0)) ∗
      genSlots16 base (startOff + 16) (fun i => f (i + 1)) n

theorem reaches_with_genSlots16 {onExit : ProcessOutcome → Prop} {pc base : BitVec 64}
    (startOff n : Nat) (hbnd : startOff + 16 * n ≤ 2 ^ 64)
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ f : Nat → BitVec 128,
      Reaches onExit pc (genSlots16 base startOff f n ∗ P) post) :
    Reaches onExit pc (ptsToUninit (base + BitVec.ofNat 64 startOff) (16 * n) ∗ P) post := by
  induction n generalizing startOff P with
  | zero =>
    have he : ptsToUninit (base + BitVec.ofNat 64 startOff) 0 = AtomSep.emp := AtomSep.ptsToUninit_zero _
    simpa [genSlots16, he] using h (fun _ => 0#128)
  | succ m ih =>
    have hsp : ptsToUninit (base + BitVec.ofNat 64 startOff) (16 * (m + 1)) =
        (ptsToUninit (base + BitVec.ofNat 64 startOff) 16 ∗
         ptsToUninit (base + BitVec.ofNat 64 (startOff + 16)) (16 * m)) := by
      rw [show 16 * (m + 1) = 16 + 16 * m by omega]
      exact uninit_split_at base startOff 16 (16 * m) (by omega)
    rw [hsp, AtomSep.sepConj_assoc]
    refine Reaches.materialize_uninit (base + BitVec.ofNat 64 startOff) 16 fun bs hbs => ?_
    have hbs128 : bs = leBytes128 (word128OfBytesLE bs 0) := by
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega),
          List.drop_zero, List.take_of_length_le (by omega)]
    rw [hbs128, AtomSep.sepConj_comm (ptsTo _ _ _), AtomSep.sepConj_assoc]
    refine ih (startOff + 16) (by omega) fun g => ?_
    have hg := h (fun i => match i with | 0 => word128OfBytesLE bs 0 | k + 1 => g k)
    dsimp only [genSlots16] at hg
    refine Reaches.mono_pre ?_ hg
    sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase
