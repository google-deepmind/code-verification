/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline  -- proof-setup: allow-public-import statements use `AuthPTag`, `pqAuthPrimIface`, `pqPrfMkIface`, `pqPrfHmacIface`, `pqAuthSigAndDdhIface`
public import Computational.Proofs.WordRAM.Form1.PqPrimAnsBg  -- proof-setup: allow-public-import statements use `fsWordAg`, `primCap`, `primVal`
public import Computational.Proofs.WordRAM.Form1.QueryCapTransferS  -- proof-setup: allow-public-import statements use `capChalS`, `AnswersInSInv`

/-!
# Auth primitive and challenger answers inside per-tag caps (`PqAuthAnsBg`, lane L3/ADV)

Untrusted, proofs only. Discharges the `hd` / `himpl` / cache-invariant answer-membership
obligations for the four `Auth` target interfaces (`pqAuthPrimIface` at `authBg w nAns`,
`pqPrfMkIface` at `authChalBg w nAns`, `pqPrfHmacIface` at `authChalBg w nAns`, and
`pqAuthSigAndDdhIface` at `authSigDdhBg w nAns`) under `0 < w`, `12·w ≤ nAns`, `2^16 ≤ nAns`,
without importing any parked `c64-port` module:

1. **Per-tag caps (`authBg`, `authChalBg`, `authSigDdhBg`)**, `*_cases`, and `*_fits`.
2. **Unconditional `hd` (default answers)** on **all four** `Auth` interfaces (`capDefault`):
   `authBg_default`, `authChalBg_mk_default`, `authChalBg_hm_default`, `authSigDdhBg_default`.
3. **Unconditional `himpl` on fixed-width `AuthPTag`s**:
   * all 11 handshake tags `.inl t` (`PTag`), and
   * `.inr .rootCreateChain` (`32 × 32`B), `.inr .chainKdfSeed` (`32`B),
     `.inr .chainKdfNext` (`32`B), `.inr (.deriveMsgKeys s)` (`32 × 32 × ≤16`B).
4. **Unconditional `himpl` and state-cache invariants on all `Auth` challenger tags**:
   * `MkCacheShort`, `mkCacheShort_nil`, `mkReal_preserves_short`, `authChalBg_mkReal_inr`
     (`PrfMsgKeys` challenger `mkReal`);
   * `IntCacheShort`, `intCacheShort_nil`, `intReal_preserves_short`, `authChalBg_intReal_inr`
     (`PrfHmac` challenger `intReal`);
   * `authSigDdhBg_gdhReal_inr`, `authSigDdhBg_sigReal_inr` (`GapDhWithSign` / `GapSigEufCma`
     challengers `gdhReal` / `sigReal`).
5. **Exact byte-length laws & satisfiable guarded bounds on the 4 variable-output `FirstMsgPTag`s**
   (`.spqrInitSend`, `.spqrInitRecv`, `.aeadEnc`, `.aeadDec`):
   * `(P.aeadEnc mk ad pt).length ≤ pt.length + 24` (`aeadEnc_length_le`) and
     `P.aeadDec mk ad ct = some pt → pt.length ≤ ct.length` (`aeadDec_length_le`), proved directly
     from `CryptoWellFormedPrimitivesδ P` (never stated as an unguarded `∀ x` hypothesis, which
     would be unsatisfiable on unbounded `pt : Bytes`);
   * `SpqrOutBounded P B` (guarded by `k.length ≤ 32 ∧ r.length ≤ 32` / `m.length ≤ B`, with a
     satisfiability witness `spqrOutBounded_of_echo` proved in-file) + `AuthDomShort` /
     `authAnsPred`, yielding full `AnswersInSInv` under `capChal` / `capChalS` across all four
     `Auth` interfaces.
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp
open MainSecurity (BitCodec Fits)
open ReductionDsl (Ty PB PTag pqAtomicSig)
open SignalPqxdh (Primitives Bytes MessageKeys PrimQuery primSpec primImpl PrimBaseSpec
  primBaseImpl sigAndDdhSpec prfMsgKeysSpec prfHmacSpec CryptoWellFormedPrimitivesδ
  hmacSha256Ref sha256Ref fitBytesRef fitBytesRef_length xorBytes pkcs7Pad16 pkcs7Unpad16
  toBlocks16 fromBlocks16 cbcEncBlocks cbcEncBlocksWith cbcDecBlocks cbcDecBlocksWith
  aes256CbcEncRef aes256CbcDecRef aes256CbcHmacEncRef aes256CbcHmacDecRef
  sampleBytes32 sampleMessageKeys80 word256ToBytes word128ToBytes)
open SignalPqxdh.Costed (FirstMsgPTag AuthPTag msgKeysT msgKeysV pqAuthPrimIface
  pqPrfMkIface pqPrfHmacIface pqAuthSigAndDdhIface sigAndDdhOracle msgKeyPrfOracle hmacPrfOracle)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primVal
  primImpl_eq_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred wireBridge)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Form1.PqTagCap (fsWordAg)
open Computational.Proofs.WordRAM.Form1.PqTagCapSig (bool_encode_length)
open Computational.Proofs.WordRAM.Form1.PqPrimAnsBound (wordCodec_length pb_bits_le
  primCap primCap_le primVal_encode_le default_encode_le sig_encode_le ddh_encode_le
  sigSign_length)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (capChal answersInSInv_capChal)
open Computational.Proofs.WordRAM.Form1.QueryCapTransferS (capChalS answersInSInv_capChalS)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (gdhReal sigReal mkReal intReal)

namespace Computational.Proofs.WordRAM.Form1.PqAuthAnsBg

/-! ## 1. Per-tag caps (`authBg`, `authChalBg`, `authSigDdhBg`) -/

/-- **Per-tag answer caps for `AuthPTag`**: one word (`w` bits) at the `bool` codomains
`isCanonical` / `sigVerify`, and `nAns` everywhere else. -/
@[expose] def authBg (w nAns : Nat) : AuthPTag → Nat
  | .inl .isCanonical => w
  | .inl (.sigVerify _) => w
  | _ => nAns

/-- Per-tag caps for a challenger interface `AuthPTag ⊕ T` whose challenger codomains are
`pbytes`-based (`msgKeyPrfOracle`, `hmacPrfOracle`): `authBg` on primitives, `nAns` on challenger. -/
@[expose] def authChalBg {T : Type} (w nAns : Nat) : AuthPTag ⊕ T → Nat
  | .inl t => authBg w nAns t
  | .inr _ => nAns

/-- Per-tag caps for `pqAuthSigAndDdhIface`: `authBg` on primitives, `nAns` on signing, and one
word (`w` bits) on the DDH oracle. -/
@[expose] def authSigDdhBg (w nAns : Nat) : AuthPTag ⊕ (ℕ+ ⊕ Unit) → Nat
  | .inl t => authBg w nAns t
  | .inr (.inl _) => nAns
  | .inr (.inr ()) => w

theorem authBg_cases (w nAns : Nat) (hw : 0 < w) (g : pqAuthPrimIface.Tag) :
    nAns ≤ authBg w nAns g ∨
      ∀ y : (pqAuthPrimIface.cod g).denote,
        (@BitCodec.encode _ ((pqAuthPrimIface.cod g).wordCodec w) y).length ≤ authBg w nAns g := by
  rcases g with t | _
  · cases t <;>
      first
      | exact Or.inl le_rfl
      | exact Or.inr fun y => (bool_encode_length w hw y).le
  · exact Or.inl le_rfl

theorem authChalBg_cases_mk (w nAns : Nat) (hw : 0 < w) (g : pqPrfMkIface.Tag) :
    nAns ≤ authChalBg w nAns g ∨
      ∀ y : (pqPrfMkIface.cod g).denote,
        (@BitCodec.encode _ ((pqPrfMkIface.cod g).wordCodec w) y).length ≤ authChalBg w nAns g := by
  rcases g with t | _
  · exact authBg_cases w nAns hw t
  · exact Or.inl le_rfl

theorem authChalBg_cases_hm (w nAns : Nat) (hw : 0 < w) (g : pqPrfHmacIface.Tag) :
    nAns ≤ authChalBg w nAns g ∨
      ∀ y : (pqPrfHmacIface.cod g).denote,
        (@BitCodec.encode _ ((pqPrfHmacIface.cod g).wordCodec w) y).length ≤
          authChalBg w nAns g := by
  rcases g with t | _
  · exact authBg_cases w nAns hw t
  · exact Or.inl le_rfl

theorem authSigDdhBg_cases (w nAns : Nat) (hw : 0 < w) (g : pqAuthSigAndDdhIface.Tag) :
    nAns ≤ authSigDdhBg w nAns g ∨
      ∀ y : (pqAuthSigAndDdhIface.cod g).denote,
        (@BitCodec.encode _ ((pqAuthSigAndDdhIface.cod g).wordCodec w) y).length ≤
          authSigDdhBg w nAns g := by
  rcases g with t | (m | u)
  · exact authBg_cases w nAns hw t
  · exact Or.inl le_rfl
  · cases u
    exact Or.inr fun y => (bool_encode_length w hw y).le

theorem authBg_fits (w nAns : Nat) (hn : Fits w nAns) (g : AuthPTag) :
    Fits w (authBg w nAns g) := by
  have hw : Fits w w := Nat.lt_two_pow_self
  rcases g with t | _
  · cases t <;> first | exact hn | exact hw
  · exact hn

theorem authChalBg_fits {T : Type} (w nAns : Nat) (hn : Fits w nAns) (g : AuthPTag ⊕ T) :
    Fits w (authChalBg w nAns g) := by
  rcases g with t | _
  · exact authBg_fits w nAns hn t
  · exact hn

theorem authSigDdhBg_fits (w nAns : Nat) (hn : Fits w nAns) (g : AuthPTag ⊕ (ℕ+ ⊕ Unit)) :
    Fits w (authSigDdhBg w nAns g) := by
  rcases g with t | (_ | u)
  · exact authBg_fits w nAns hn t
  · exact hn
  · cases u
    exact Nat.lt_two_pow_self

/-! ## 2. Word-codec bit-length helpers for `PB`, `msgKeysT`, `opt`, and `FirstMsgPTag` -/

section Helpers

variable {w : Nat}

theorem pb_encode_bits_le (hw : 0 < w) (k : ℕ+) (l : Bytes) (B : Nat) (hl : l.length ≤ B) :
    (@BitCodec.encode _ ((PB (ℓ := 0) (Pt := Empty) k).wordCodec w) l).length ≤ 2 * w + 9 * B := by
  rw [wordCodec_length hw (PB (ℓ := 0) (Pt := Empty) k) l]
  exact pb_bits_le hw k l B hl

theorem prod_pb32_encode_bits_le (hw : 0 < w) (p : Bytes × Bytes)
    (h1 : p.1.length ≤ 32) (h2 : p.2.length ≤ 32) :
    (@BitCodec.encode _ ((Ty.prod (PB (ℓ := 0) (Pt := Empty) 32)
      (PB (ℓ := 0) (Pt := Empty) 32)).wordCodec w) p).length ≤ 4 * w + 576 := by
  rw [wordCodec_length hw (Ty.prod (PB (ℓ := 0) (Pt := Empty) 32)
    (PB (ℓ := 0) (Pt := Empty) 32)) p]
  have hb1 := pb_bits_le hw 32 p.1 32 h1
  have hb2 := pb_bits_le hw 32 p.2 32 h2
  simp only [Ty.wordEnc, List.length_append, Nat.add_mul] at hb1 hb2 ⊢
  omega

theorem msgKeysT_bits_le (hw : 0 < w) (v : msgKeysT.denote)
    (h1 : List.length (α := UInt8) v.1 ≤ 32) (h2 : List.length (α := UInt8) v.2.1 ≤ 32)
    (h3 : List.length (α := UInt8) v.2.2 ≤ 16) :
    (@BitCodec.encode _ (msgKeysT.wordCodec w) v).length ≤ 6 * w + 720 := by
  rw [wordCodec_length hw]
  obtain ⟨a, b, c⟩ := v
  have ha := pb_bits_le hw 32 a 32 h1
  have hb := pb_bits_le hw 32 b 32 h2
  have hc := pb_bits_le hw 16 c 16 h3
  simp only [Ty.wordEnc, List.length_append, Nat.add_mul] at ha hb hc ⊢
  omega

theorem opt_pb_bits_le (hw : 0 < w) (k : ℕ+) (v : (Ty.opt (PB (ℓ := 0) (Pt := Empty) k)).denote)
    (B : Nat) (hv : ∀ s : Bytes, v = some s → s.length ≤ B) :
    (@BitCodec.encode _ ((Ty.opt (PB (ℓ := 0) (Pt := Empty) k)).wordCodec w) v).length ≤
      3 * w + 9 * B := by
  rw [wordCodec_length hw]
  rcases v with _ | s
  · simp [Ty.wordEnc]; omega
  · have hs := pb_bits_le hw k s B (hv s rfl)
    simp only [Ty.wordEnc, List.length_cons, Nat.add_mul, Nat.one_mul] at hs ⊢
    omega

theorem spqrSend_bits_le (hw : 0 < w) (p c : ℕ+)
    (v : (FirstMsgPTag.cod (.spqrInitSend p c)).denote) (B₁ B₂ : Nat)
    (hv : ∀ stA : Bytes, ∀ salt? : Option Bytes, ∀ pqMsg : Bytes,
      v = some (stA, salt?, pqMsg) →
      stA.length ≤ B₁ ∧ (∀ s, salt? = some s → s.length ≤ 32) ∧ pqMsg.length ≤ B₂) :
    (@BitCodec.encode _ ((FirstMsgPTag.cod (.spqrInitSend p c)).wordCodec w) v).length ≤
      8 * w + 9 * (B₁ + B₂) + 288 := by
  rw [wordCodec_length hw]
  rcases v with _ | ⟨stA, salt?, pqMsg⟩
  · simp [Ty.wordEnc]; omega
  · obtain ⟨hA, hS, hM⟩ := hv stA salt? pqMsg rfl
    have h1 := pb_bits_le hw p stA B₁ hA
    have h2 := opt_pb_bits_le hw 32 salt? 32 hS
    rw [wordCodec_length hw] at h2
    have h3 := pb_bits_le hw c pqMsg B₂ hM
    simp only [Ty.wordEnc, List.length_cons, List.length_append, Nat.add_mul, Nat.one_mul] at h1 h2 h3 ⊢
    omega

theorem spqrRecv_bits_le (hw : 0 < w) (p c : ℕ+)
    (v : (FirstMsgPTag.cod (.spqrInitRecv p c)).denote) (B₁ : Nat)
    (hv : ∀ stB : Bytes, ∀ salt? : Option Bytes,
      v = some (stB, salt?) → stB.length ≤ B₁ ∧ (∀ s, salt? = some s → s.length ≤ 32)) :
    (@BitCodec.encode _ ((FirstMsgPTag.cod (.spqrInitRecv p c)).wordCodec w) v).length ≤
      6 * w + 9 * B₁ + 288 := by
  rw [wordCodec_length hw]
  rcases v with _ | ⟨stB, salt?⟩
  · simp [Ty.wordEnc]; omega
  · obtain ⟨hB, hS⟩ := hv stB salt? rfl
    have h1 := pb_bits_le hw p stB B₁ hB
    have h2 := opt_pb_bits_le hw 32 salt? 32 hS
    rw [wordCodec_length hw] at h2
    simp only [Ty.wordEnc, List.length_cons, List.length_append, Nat.add_mul, Nat.one_mul] at h1 h2 ⊢
    omega

end Helpers

/-! ## 3. Unconditional `hd` (default answers) on all four `Auth` interfaces -/

section Defaults

/-- The `capQ₀` default answer table `fun _ => default` on `T`. -/
@[expose] def capDefault {ι : Type} (T : OracleSpec ι) [∀ i, Inhabited (T.Range i)] :
    (i : ι) → T.Range i :=
  fun _ => default

variable {w nAns : Nat}

theorem primCap_le_authBg (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns) (t : PTag) :
    primCap w t ≤ authBg w nAns (.inl t) := by
  cases t <;> first | exact le_rfl | exact primCap_le h12 h16 _

theorem fmDefault_encode_le (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (t : FirstMsgPTag) (x : t.dom.denote) :
    (@BitCodec.encode _ (t.cod.wordCodec w)
      (t.dec x (default : primSpec.Range (t.enc x)))).length ≤ nAns := by
  cases t with
  | rootCreateChain =>
    obtain ⟨_, _⟩ := x
    exact (prod_pb32_encode_bits_le hw ([], []) (Nat.zero_le 32) (Nat.zero_le 32)).trans (by omega)
  | chainKdfSeed =>
    exact (pb_encode_bits_le hw 32 [] 32 (Nat.zero_le 32)).trans (by omega)
  | chainKdfNext =>
    exact (pb_encode_bits_le hw 32 [] 32 (Nat.zero_le 32)).trans (by omega)
  | spqrInitSend p c =>
    obtain ⟨_, _⟩ := x
    exact (spqrSend_bits_le hw p c none 0 0 (fun _ _ _ h => by cases h)).trans (by omega)
  | spqrInitRecv p c =>
    obtain ⟨_, _⟩ := x
    exact (spqrRecv_bits_le hw p c none 0 (fun _ _ h => by cases h)).trans (by omega)
  | deriveMsgKeys s =>
    obtain ⟨_, _⟩ := x
    exact (msgKeysT_bits_le hw (msgKeysV default)
      (Nat.zero_le 32) (Nat.zero_le 32) (Nat.zero_le 16)).trans (by omega)
  | aeadEnc a m c =>
    obtain ⟨_, _, _⟩ := x
    exact (pb_encode_bits_le hw c [] 0 le_rfl).trans (by omega)
  | aeadDec a c m =>
    obtain ⟨_, _, _⟩ := x
    exact (opt_pb_bits_le hw m none 0 (fun _ h => by cases h)).trans (by omega)

/-- **Unconditional `hd` on `pqAuthPrimIface` (`authBg`).** -/
theorem authBg_default (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (g : pqAuthPrimIface.Tag) (x : (pqAuthPrimIface.dom g).denote) :
    fsWordAg w pqAuthPrimIface (authBg w nAns) g x
      (pqAuthPrimIface.dec g x (capDefault PrimBaseSpec (pqAuthPrimIface.enc g x))) := by
  rcases g with t | t
  · exact (default_encode_le hw t x).trans (primCap_le_authBg h12 h16 t)
  · exact fmDefault_encode_le hw h12 h16 t x

/-- **Unconditional `hd` on `pqPrfMkIface` (`authChalBg`).** -/
theorem authChalBg_mk_default (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (g : pqPrfMkIface.Tag) (x : (pqPrfMkIface.dom g).denote) :
    fsWordAg w pqPrfMkIface (authChalBg w nAns) g x
      (pqPrfMkIface.dec g x
        (capDefault (PrimBaseSpec + prfMsgKeysSpec) (pqPrfMkIface.enc g x))) := by
  rcases g with t | s
  · exact authBg_default hw h12 h16 t x
  · change (@BitCodec.encode _ (msgKeysT.wordCodec w) (msgKeysV default)).length ≤ nAns
    exact (msgKeysT_bits_le hw (msgKeysV default)
      (Nat.zero_le 32) (Nat.zero_le 32) (Nat.zero_le 16)).trans (by omega)

/-- **Unconditional `hd` on `pqPrfHmacIface` (`authChalBg`).** -/
theorem authChalBg_hm_default (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (g : pqPrfHmacIface.Tag) (x : (pqPrfHmacIface.dom g).denote) :
    fsWordAg w pqPrfHmacIface (authChalBg w nAns) g x
      (pqPrfHmacIface.dec g x
        (capDefault (PrimBaseSpec + prfHmacSpec) (pqPrfHmacIface.enc g x))) := by
  rcases g with t | m
  · exact authBg_default hw h12 h16 t x
  · change (@BitCodec.encode _ ((PB (ℓ := 0) (Pt := Empty) 32).wordCodec w)
      ([] : Bytes)).length ≤ nAns
    exact (pb_encode_bits_le hw 32 [] 32 (Nat.zero_le 32)).trans (by omega)

/-- **Unconditional `hd` on `pqAuthSigAndDdhIface` (`authSigDdhBg`).** -/
theorem authSigDdhBg_default (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (g : pqAuthSigAndDdhIface.Tag) (x : (pqAuthSigAndDdhIface.dom g).denote) :
    fsWordAg w pqAuthSigAndDdhIface (authSigDdhBg w nAns) g x
      (pqAuthSigAndDdhIface.dec g x
        (capDefault (PrimBaseSpec + sigAndDdhSpec) (pqAuthSigAndDdhIface.enc g x))) := by
  rcases g with t | c
  · exact authBg_default hw h12 h16 t x
  · rcases c with m | u
    · change (@BitCodec.encode _ ((PB (ℓ := 0) (Pt := Empty) 64).wordCodec w)
        ([] : Bytes)).length ≤ nAns
      exact (pb_encode_bits_le hw 64 [] 64 (Nat.zero_le 64)).trans (by omega)
    · cases u
      exact ddh_encode_le hw false

end Defaults

/-! ## 4. Byte-length laws of `FirstMsgPTag` under `CryptoWellFormedPrimitivesδ P` -/

theorem hmacSha256Ref_length (P : Primitives) (key msg : Bytes) :
    (hmacSha256Ref P key msg).length = 32 := by
  simp [hmacSha256Ref, sha256Ref, fitBytesRef_length]

theorem rootCreateChain_lengths {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (rk dh : Bytes) :
    (P.rootCreateChain rk dh).1.length = 32 ∧ (P.rootCreateChain rk dh).2.length = 32 := by
  rw [hP.rootCreateChain_eq_ref]
  simp [SignalPqxdh.rootCreateChainRef, hmacSha256Ref_length]

theorem chainKdfSeed_length {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (ck : Bytes) :
    (P.chainKdfSeed ck).length = 32 := by
  rw [hP.chainKdfSeed_eq_ref]
  exact hmacSha256Ref_length P ck [0x01]

theorem chainKdfNext_length {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (ck : Bytes) :
    (P.chainKdfNext ck).length = 32 := by
  rw [hP.chainKdfNext_eq_ref]
  exact hmacSha256Ref_length P ck [0x02]

theorem deriveMsgKeys_lengths {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (mkSeed : Bytes) (salt? : Option Bytes) :
    (P.deriveMsgKeys mkSeed salt?).cipherKey.length = 32 ∧
    (P.deriveMsgKeys mkSeed salt?).macKey.length = 32 ∧
    (P.deriveMsgKeys mkSeed salt?).iv.length ≤ 16 := by
  rw [hP.deriveMsgKeys_eq_ref]
  simp only [SignalPqxdh.deriveMsgKeysRef, hmacSha256Ref_length, true_and]
  exact List.length_take_le 16 _

theorem spqrInitSend_salt_len {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (k r stA salt pqMsg : Bytes)
    (h : P.spqrInitSend k r = some (stA, some salt, pqMsg)) :
    salt.length ≤ 32 := by
  obtain ⟨stB, hB⟩ := hP.spqr_corr k r stA (some salt) pqMsg h
  exact hP.spqrInitRecv_salt_len k pqMsg stB salt hB

private theorem toBlocks16_length_mul_le (bs : Bytes) :
    16 * (toBlocks16 bs).length ≤ bs.length := by
  unfold toBlocks16
  split_ifs with h
  · have ih := toBlocks16_length_mul_le (bs.drop 16)
    simp only [List.length_cons, List.length_drop] at ih ⊢
    omega
  · simp
termination_by bs.length
decreasing_by
  simp_wf
  omega

private theorem fromBlocks16_length_le_16 :
    ∀ (blks : List Bytes), (∀ b ∈ blks, b.length ≤ 16) →
      (fromBlocks16 blks).length ≤ 16 * blks.length
  | [], _ => by simp [fromBlocks16]
  | b :: rest, h => by
    have hb := h b (List.mem_cons_self ..)
    have ih := fromBlocks16_length_le_16 rest (fun x hx => h x (List.mem_cons_of_mem b hx))
    change (b ++ fromBlocks16 rest).length ≤ 16 * (rest.length + 1)
    rw [List.length_append]
    omega

private theorem cbcEncBlocksWith_props (aesEnc : Bytes → Bytes → Bytes) (key : Bytes) :
    ∀ (blks : List Bytes) (iv : Bytes),
      (cbcEncBlocksWith aesEnc key iv blks).length = blks.length ∧
      (∀ c ∈ cbcEncBlocksWith aesEnc key iv blks, c.length ≤ 16)
  | [], _ => by simp [cbcEncBlocksWith]
  | blk :: rest, iv => by
    simp only [cbcEncBlocksWith, List.length_cons]
    obtain ⟨ih1, ih2⟩ := cbcEncBlocksWith_props aesEnc key rest
      (fitBytesRef 16 (aesEnc (fitBytesRef 32 key) (xorBytes (fitBytesRef 16 blk) (fitBytesRef 16 iv))))
    refine ⟨congrArg (· + 1) ih1, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hrest
    · exact (fitBytesRef_length 16 _).le
    · exact ih2 c hrest

private theorem cbcDecBlocksWith_props (aesDec : Bytes → Bytes → Bytes) (key : Bytes) :
    ∀ (blks : List Bytes) (iv : Bytes),
      (cbcDecBlocksWith aesDec key iv blks).length = blks.length ∧
      (∀ c ∈ cbcDecBlocksWith aesDec key iv blks, c.length ≤ 16)
  | [], _ => by simp [cbcDecBlocksWith]
  | ctBlk :: rest, iv => by
    simp only [cbcDecBlocksWith, List.length_cons]
    obtain ⟨ih1, ih2⟩ := cbcDecBlocksWith_props aesDec key rest (fitBytesRef 16 ctBlk)
    refine ⟨congrArg (· + 1) ih1, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hrest
    · simp only [xorBytes, List.length_zipWith, fitBytesRef_length]
      omega
    · exact ih2 c hrest

private theorem pkcs7Unpad16_length_le {padded pt : Bytes}
    (h : pkcs7Unpad16 padded = some pt) : pt.length ≤ padded.length := by
  unfold pkcs7Unpad16 at h
  rcases hrev : padded.reverse with _ | ⟨padByte, revRest⟩ <;> rw [hrev] at h
  · cases h
  · dsimp only at h
    split_ifs at h
    cases h
    have hlen : padded.reverse.length = padded.length := List.length_reverse
    rw [hrev, List.length_cons] at hlen
    simp only [List.length_reverse, List.length_drop]
    omega

/-- **Exact byte-length bound on `P.aeadEnc`** from `CryptoWellFormedPrimitivesδ P`. -/
theorem aeadEnc_length_le {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (mk : MessageKeys) (ad pt : Bytes) :
    (P.aeadEnc mk ad pt).length ≤ pt.length + 24 := by
  rw [hP.aeadEnc_eq_ref]
  unfold aes256CbcHmacEncRef aes256CbcEncRef cbcEncBlocks
  dsimp only
  rw [List.length_append]
  set blks := cbcEncBlocksWith P.aesEncBlock mk.cipherKey mk.iv (toBlocks16 (pkcs7Pad16 pt))
  set ct := fromBlocks16 blks
  have hmac_le : ((hmacSha256Ref P mk.macKey (SignalPqxdh.aeadMacInput ad ct)).take 8).length ≤ 8 :=
    List.length_take_le 8 _
  obtain ⟨hlen, hmem⟩ := cbcEncBlocksWith_props P.aesEncBlock mk.cipherKey
    (toBlocks16 (pkcs7Pad16 pt)) mk.iv
  have hblks : blks.length = (toBlocks16 (pkcs7Pad16 pt)).length := hlen
  have hfb : ct.length ≤ 16 * blks.length := fromBlocks16_length_le_16 blks hmem
  have htb := toBlocks16_length_mul_le (pkcs7Pad16 pt)
  have hpad : (pkcs7Pad16 pt).length ≤ pt.length + 16 := by
    simp only [pkcs7Pad16, List.length_append, List.length_replicate]
    omega
  omega

/-- **Exact byte-length bound on `P.aeadDec`** from `CryptoWellFormedPrimitivesδ P`. -/
theorem aeadDec_length_le {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (mk : MessageKeys) (ad ct pt : Bytes) (h : P.aeadDec mk ad ct = some pt) :
    pt.length ≤ ct.length := by
  rw [hP.aeadDec_eq_ref] at h
  unfold aes256CbcHmacDecRef aes256CbcDecRef cbcDecBlocks at h
  dsimp only at h
  split_ifs at h
  have hunpad := pkcs7Unpad16_length_le h
  obtain ⟨hlen, hmem⟩ := cbcDecBlocksWith_props P.aesDecBlock mk.cipherKey
    (toBlocks16 (ct.take (ct.length - 8))) mk.iv
  have hfb := fromBlocks16_length_le_16 _ hmem
  have htb := toBlocks16_length_mul_le (ct.take (ct.length - 8))
  have htake : (ct.take (ct.length - 8)).length ≤ ct.length :=
    (List.length_take_le (ct.length - 8) ct).trans (Nat.sub_le _ _)
  omega

/-! ## 5. Unconditional & guarded `himpl` on `AuthPTag` -/

section AuthPrimHimpl

variable {w nAns : Nat}

/-- **Unconditional `himpl` on the 11 handshake tags `.inl t` of `pqAuthPrimIface`.** -/
theorem authBg_primVal_inl {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns) (t : PTag)
    (x : (pqAuthPrimIface.dom (.inl t)).denote) :
    fsWordAg w pqAuthPrimIface (authBg w nAns) (.inl t) x
      (pqAuthPrimIface.dec (.inl t) x (primVal P (AuthPTag.enc (.inl t) x))) :=
  (primVal_encode_le hP hw t x).trans (primCap_le_authBg h12 h16 t)

/-- **Unconditional `himpl` on `.inr .rootCreateChain`.** -/
theorem authBg_rootCreateChain {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (x : (pqAuthPrimIface.dom (.inr .rootCreateChain)).denote) :
    fsWordAg w pqAuthPrimIface (authBg w nAns) (.inr .rootCreateChain) x
      (pqAuthPrimIface.dec (.inr .rootCreateChain) x
        (primVal P (AuthPTag.enc (.inr .rootCreateChain) x))) := by
  obtain ⟨rk, dh⟩ := x
  obtain ⟨h1, h2⟩ := rootCreateChain_lengths hP rk dh
  change (@BitCodec.encode _ ((Ty.prod (PB (ℓ := 0) (Pt := Empty) 32)
    (PB (ℓ := 0) (Pt := Empty) 32)).wordCodec w) (P.rootCreateChain rk dh)).length ≤ nAns
  exact (prod_pb32_encode_bits_le hw _ h1.le h2.le).trans (by omega)

/-- **Unconditional `himpl` on `.inr .chainKdfSeed`.** -/
theorem authBg_chainKdfSeed {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (x : (pqAuthPrimIface.dom (.inr .chainKdfSeed)).denote) :
    fsWordAg w pqAuthPrimIface (authBg w nAns) (.inr .chainKdfSeed) x
      (pqAuthPrimIface.dec (.inr .chainKdfSeed) x
        (primVal P (AuthPTag.enc (.inr .chainKdfSeed) x))) := by
  change (@BitCodec.encode _ ((PB (ℓ := 0) (Pt := Empty) 32).wordCodec w)
    (P.chainKdfSeed x)).length ≤ nAns
  exact (pb_encode_bits_le hw 32 _ 32 (chainKdfSeed_length hP x).le).trans (by omega)

/-- **Unconditional `himpl` on `.inr .chainKdfNext`.** -/
theorem authBg_chainKdfNext {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (x : (pqAuthPrimIface.dom (.inr .chainKdfNext)).denote) :
    fsWordAg w pqAuthPrimIface (authBg w nAns) (.inr .chainKdfNext) x
      (pqAuthPrimIface.dec (.inr .chainKdfNext) x
        (primVal P (AuthPTag.enc (.inr .chainKdfNext) x))) := by
  change (@BitCodec.encode _ ((PB (ℓ := 0) (Pt := Empty) 32).wordCodec w)
    (P.chainKdfNext x)).length ≤ nAns
  exact (pb_encode_bits_le hw 32 _ 32 (chainKdfNext_length hP x).le).trans (by omega)

/-- **Unconditional `himpl` on `.inr (.deriveMsgKeys s)`.** -/
theorem authBg_deriveMsgKeys {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns) (s : ℕ+)
    (x : (pqAuthPrimIface.dom (.inr (.deriveMsgKeys s))).denote) :
    fsWordAg w pqAuthPrimIface (authBg w nAns) (.inr (.deriveMsgKeys s)) x
      (pqAuthPrimIface.dec (.inr (.deriveMsgKeys s)) x
        (primVal P (AuthPTag.enc (.inr (.deriveMsgKeys s)) x))) := by
  obtain ⟨mkSeed, salt?⟩ := x
  obtain ⟨h1, h2, h3⟩ := deriveMsgKeys_lengths hP mkSeed salt?
  change (@BitCodec.encode _ (msgKeysT.wordCodec w)
    (msgKeysV (P.deriveMsgKeys mkSeed salt?))).length ≤ nAns
  exact (msgKeysT_bits_le hw (msgKeysV (P.deriveMsgKeys mkSeed salt?))
    h1.le h2.le h3).trans (by omega)

/-- **Component-bounded `himpl` on `.inr (.spqrInitSend p c)`.** Note `salt` is bounded
unconditionally by `32` bytes via `spqrInitSend_salt_len hP`. -/
theorem authBg_spqrInitSend_of {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hw : 0 < w) (p c : ℕ+) (x : (pqAuthPrimIface.dom (.inr (.spqrInitSend p c))).denote)
    (B₁ B₂ : Nat) (hB : 8 * w + 9 * (B₁ + B₂) + 288 ≤ nAns)
    (hout : ∀ stA salt? pqMsg, P.spqrInitSend x.1 x.2 = some (stA, salt?, pqMsg) →
      stA.length ≤ B₁ ∧ pqMsg.length ≤ B₂) :
    fsWordAg w pqAuthPrimIface (authBg w nAns) (.inr (.spqrInitSend p c)) x
      (pqAuthPrimIface.dec (.inr (.spqrInitSend p c)) x
        (primVal P (AuthPTag.enc (.inr (.spqrInitSend p c)) x))) := by
  obtain ⟨k, r⟩ := x
  change (@BitCodec.encode _ ((FirstMsgPTag.cod (.spqrInitSend p c)).wordCodec w)
    (P.spqrInitSend k r)).length ≤ nAns
  refine (spqrSend_bits_le hw p c (P.spqrInitSend k r) B₁ B₂ ?_).trans hB
  intro stA salt? pqMsg heq
  obtain ⟨hA, hM⟩ := hout stA salt? pqMsg heq
  refine ⟨hA, fun s hs => ?_, hM⟩
  subst hs
  exact spqrInitSend_salt_len hP k r stA s pqMsg heq

/-- **Component-bounded `himpl` on `.inr (.spqrInitRecv p c)`.** Note `salt` is bounded
unconditionally by `32` bytes via `hP.spqrInitRecv_salt_len`. -/
theorem authBg_spqrInitRecv_of {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hw : 0 < w) (p c : ℕ+) (x : (pqAuthPrimIface.dom (.inr (.spqrInitRecv p c))).denote)
    (B₁ : Nat) (hB : 6 * w + 9 * B₁ + 288 ≤ nAns)
    (hout : ∀ stB salt?, P.spqrInitRecv x.1 x.2 = some (stB, salt?) → stB.length ≤ B₁) :
    fsWordAg w pqAuthPrimIface (authBg w nAns) (.inr (.spqrInitRecv p c)) x
      (pqAuthPrimIface.dec (.inr (.spqrInitRecv p c)) x
        (primVal P (AuthPTag.enc (.inr (.spqrInitRecv p c)) x))) := by
  obtain ⟨k, m⟩ := x
  change (@BitCodec.encode _ ((FirstMsgPTag.cod (.spqrInitRecv p c)).wordCodec w)
    (P.spqrInitRecv k m)).length ≤ nAns
  refine (spqrRecv_bits_le hw p c (P.spqrInitRecv k m) B₁ ?_).trans hB
  intro stB salt? heq
  refine ⟨hout stB salt? heq, fun s hs => ?_⟩
  subst hs
  exact hP.spqrInitRecv_salt_len k m stB s heq

/-- **Plaintext-bounded `himpl` on `.inr (.aeadEnc a m c)`** (no extra assumption on `P`). -/
theorem authBg_aeadEnc_of {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hw : 0 < w) (a m c : ℕ+) (x : (pqAuthPrimIface.dom (.inr (.aeadEnc a m c))).denote)
    (B_pt : Nat) (hpt : List.length (α := UInt8) x.2.2 ≤ B_pt)
    (hB : 2 * w + 9 * (B_pt + 24) ≤ nAns) :
    fsWordAg w pqAuthPrimIface (authBg w nAns) (.inr (.aeadEnc a m c)) x
      (pqAuthPrimIface.dec (.inr (.aeadEnc a m c)) x
        (primVal P (AuthPTag.enc (.inr (.aeadEnc a m c)) x))) := by
  obtain ⟨k, ad, pt⟩ := x
  have hpt' : List.length (α := UInt8) pt ≤ B_pt := hpt
  change (@BitCodec.encode _ ((PB (ℓ := 0) (Pt := Empty) c).wordCodec w)
    (P.aeadEnc (SignalPqxdh.Costed.msgKeysOfV k) ad pt)).length ≤ nAns
  have hlen : (P.aeadEnc (SignalPqxdh.Costed.msgKeysOfV k) ad pt).length ≤ B_pt + 24 :=
    (aeadEnc_length_le hP _ ad pt).trans (Nat.add_le_add_right hpt' 24)
  exact (pb_encode_bits_le hw c _ (B_pt + 24) hlen).trans hB

/-- **Ciphertext-bounded `himpl` on `.inr (.aeadDec a c m)`** (no extra assumption on `P`). -/
theorem authBg_aeadDec_of {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hw : 0 < w) (a c m : ℕ+) (x : (pqAuthPrimIface.dom (.inr (.aeadDec a c m))).denote)
    (B_ct : Nat) (hct : List.length (α := UInt8) x.2.2 ≤ B_ct)
    (hB : 3 * w + 9 * B_ct ≤ nAns) :
    fsWordAg w pqAuthPrimIface (authBg w nAns) (.inr (.aeadDec a c m)) x
      (pqAuthPrimIface.dec (.inr (.aeadDec a c m)) x
        (primVal P (AuthPTag.enc (.inr (.aeadDec a c m)) x))) := by
  obtain ⟨k, ad, ct⟩ := x
  have hct' : List.length (α := UInt8) ct ≤ B_ct := hct
  change (@BitCodec.encode _ ((Ty.opt (PB (ℓ := 0) (Pt := Empty) m)).wordCodec w)
    (P.aeadDec (SignalPqxdh.Costed.msgKeysOfV k) ad ct)).length ≤ nAns
  refine (opt_pb_bits_le hw m (P.aeadDec (SignalPqxdh.Costed.msgKeysOfV k) ad ct) B_ct ?_).trans hB
  intro pt hdec
  exact (aeadDec_length_le hP _ ad ct pt hdec).trans hct'

/-- **Satisfiable SPQR output-byte bound** on well-sized (`≤ 32`-byte key/coins, `≤ B`-byte
message) inputs. Satisfied by `idealRoundtripPrimitives` at `B = 32` (`spqrOutBounded_of_echo`
below) and by bounded-output SPQR models at `B = authMaxWireLen`. -/
@[expose] def SpqrOutBounded (P : Primitives) (B : Nat) : Prop :=
  (∀ k r stA salt? pqMsg, k.length ≤ 32 → r.length ≤ 32 →
    P.spqrInitSend k r = some (stA, salt?, pqMsg) → stA.length ≤ B ∧ pqMsg.length ≤ B) ∧
  (∀ k m stB salt?, k.length ≤ 32 → m.length ≤ B →
    P.spqrInitRecv k m = some (stB, salt?) → stB.length ≤ B)

/-- Machine-checked satisfiability witness: any `P` echoing `pqrKey`/`coins` (such as
`CwfPrimitives.idealRoundtripPrimitives`) satisfies `SpqrOutBounded P 32`. -/
theorem spqrOutBounded_of_echo (P : Primitives) (f : Bytes → Option Bytes)
    (hSend : ∀ k r, P.spqrInitSend k r = some (k, f k, r))
    (hRecv : ∀ k m, P.spqrInitRecv k m = some (k, f k)) :
    SpqrOutBounded P 32 := by
  refine ⟨fun k r stA salt? pqMsg hk hr hs => ?_, fun k m stB salt? hk _ hr => ?_⟩
  · rw [hSend] at hs
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, -, rfl⟩ := hs
    exact ⟨hk, hr⟩
  · rw [hRecv] at hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, -⟩ := hr
    exact hk

/-- Input byte-length preconditions for the 4 variable-output `FirstMsgPTag`s (`True` on all 15
fixed-output `AuthPTag`s). -/
@[expose] def AuthDomShort (B_spqr B_pt B_ct : Nat) :
    (g : AuthPTag) → (AuthPTag.dom g).denote → Prop
  | .inr (.spqrInitSend _ _), (k, r) => k.length ≤ 32 ∧ r.length ≤ 32
  | .inr (.spqrInitRecv _ _), (k, m) => k.length ≤ 32 ∧ m.length ≤ B_spqr
  | .inr (.aeadEnc _ _ _), (_, _, pt) => pt.length ≤ B_pt
  | .inr (.aeadDec _ _ _), (_, _, ct) => ct.length ≤ B_ct
  | _, _ => True

/-- **Whole-interface `himpl` on `pqAuthPrimIface`** across all 19 `AuthPTag`s on `AuthDomShort`
queries under `CryptoWellFormedPrimitivesδ P` and `SpqrOutBounded P B_spqr`. -/
theorem authBg_primVal_of_domShort {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {B_spqr B_pt B_ct : Nat} (hSpqr : SpqrOutBounded P B_spqr)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (hB_spqr : 8 * w + 9 * (B_spqr + B_spqr) + 288 ≤ nAns)
    (hB_pt : 2 * w + 9 * (B_pt + 24) ≤ nAns)
    (hB_ct : 3 * w + 9 * B_ct ≤ nAns)
    (g : AuthPTag) (x : (pqAuthPrimIface.dom g).denote)
    (hx : AuthDomShort B_spqr B_pt B_ct g x) :
    fsWordAg w pqAuthPrimIface (authBg w nAns) g x
      (pqAuthPrimIface.dec g x (primVal P (AuthPTag.enc g x))) := by
  rcases g with t | t
  · exact authBg_primVal_inl hP hw h12 h16 t x
  · cases t with
    | rootCreateChain => exact authBg_rootCreateChain hP hw h12 h16 x
    | chainKdfSeed => exact authBg_chainKdfSeed hP hw h12 h16 x
    | chainKdfNext => exact authBg_chainKdfNext hP hw h12 h16 x
    | deriveMsgKeys s => exact authBg_deriveMsgKeys hP hw h12 h16 s x
    | spqrInitSend p c =>
      exact authBg_spqrInitSend_of hP hw p c x B_spqr B_spqr hB_spqr
        (fun stA salt? pqMsg hs => hSpqr.1 x.1 x.2 stA salt? pqMsg hx.1 hx.2 hs)
    | spqrInitRecv p c =>
      exact authBg_spqrInitRecv_of hP hw p c x B_spqr (by omega)
        (fun stB salt? hr => hSpqr.2 x.1 x.2 stB salt? hx.1 hx.2 hr)
    | aeadEnc a m c => exact authBg_aeadEnc_of hP hw a m c x B_pt hx hB_pt
    | aeadDec a c m => exact authBg_aeadDec_of hP hw a c m x B_ct hx hB_ct

end AuthPrimHimpl

/-! ## 6. Unconditional challenger `himpl` & cache invariants (`mkReal`, `intReal`, `sigReal`,
`gdhReal`) -/

section Challengers

variable {w nAns : Nat}

private theorem run_liftM_bind {σ α β : Type} (m : ProbComp α)
    (k : α → StateT σ ProbComp β) (s : σ) :
    ((liftM m : StateT σ ProbComp α) >>= k).run s = m >>= fun a => (k a).run s := by
  change (StateT.lift m >>= k).run s = _
  rw [StateT.run_bind, StateT.run_lift, bind_assoc]
  simp only [pure_bind]

theorem sampleBytes32_length {v : Bytes} (hv : v ∈ support sampleBytes32) : v.length = 32 := by
  unfold sampleBytes32 at hv
  rw [support_map] at hv
  obtain ⟨bv, -, rfl⟩ := hv
  simp [word256ToBytes]

theorem sampleMessageKeys80_lengths {v : MessageKeys} (hv : v ∈ support sampleMessageKeys80) :
    v.cipherKey.length = 32 ∧ v.macKey.length = 32 ∧ v.iv.length = 16 := by
  unfold sampleMessageKeys80 at hv
  rw [mem_support_bind_iff] at hv
  obtain ⟨ck, hck, hv⟩ := hv
  rw [mem_support_bind_iff] at hv
  obtain ⟨mk, hmk, hv⟩ := hv
  rw [mem_support_bind_iff] at hv
  obtain ⟨iv, hiv, hv⟩ := hv
  rw [support_pure, Set.mem_singleton_iff] at hv
  subst hv
  rw [support_map] at hiv
  obtain ⟨bv, -, rfl⟩ := hiv
  refine ⟨sampleBytes32_length hck, sampleBytes32_length hmk, ?_⟩
  simp [word128ToBytes]

/-- Cache invariant for `AdvTransfer.mkReal`: every cached `MessageKeys` entry has nominal byte
lengths (`32 / 32 / ≤ 16`). -/
@[expose] def MkCacheShort (cache : List (List.Vector UInt8 32 × MessageKeys)) : Prop :=
  ∀ e ∈ cache, e.2.cipherKey.length ≤ 32 ∧ e.2.macKey.length ≤ 32 ∧ e.2.iv.length ≤ 16

theorem mkCacheShort_nil : MkCacheShort [] := by simp [MkCacheShort]

/-- `mkReal` preserves `MkCacheShort` on every query (`hinv` of `answersInSInv_capChalS`). -/
theorem mkReal_preserves_short (P : Primitives) (b : Bool) (mkSeed : Bytes)
    (i : (ℕ ⊕ PrimQuery) ⊕ SignalPqxdh.PrfMsgKeysQuery)
    (s : List (List.Vector UInt8 32 × MessageKeys)) (hs : MkCacheShort s)
    (p : (PrimBaseSpec + prfMsgKeysSpec).Range i × List (List.Vector UInt8 32 × MessageKeys))
    (hp : p ∈ support ((mkReal P b mkSeed i).run s)) :
    MkCacheShort p.2 := by
  rcases i with (n | q) | qprf
  · change p ∈ support ((StateT.lift (primBaseImpl P (.inl n))).run s) at hp
    rw [StateT.run_lift, mem_support_bind_iff] at hp
    obtain ⟨_, -, hp'⟩ := hp
    rw [support_pure, Set.mem_singleton_iff] at hp'
    subst hp'
    exact hs
  · change p ∈ support ((StateT.lift (primImpl P q)).run s) at hp
    rw [primImpl_eq_pure, StateT.run_lift, pure_bind, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact hs
  · cases qprf with | derive salt =>
    cases b
    · change p ∈ support ((do
          let cache ← get
          match cache.find? (fun (s0, _) => s0 == salt) with
          | some (_, out) => return out
          | none =>
            let out ← liftM sampleMessageKeys80
            set ((salt, out) :: cache)
            return out :
          StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp MessageKeys).run s) at hp
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hp
      rcases hf : s.find? (fun (s0, _) => s0 == salt) with _ | ⟨s0, out⟩ <;> rw [hf] at hp
      · rw [run_liftM_bind, mem_support_bind_iff] at hp
        obtain ⟨out, hout, hp'⟩ := hp
        rw [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
          support_pure, Set.mem_singleton_iff] at hp'
        subst hp'
        obtain ⟨h1, h2, h3⟩ := sampleMessageKeys80_lengths hout
        intro e he
        rcases List.mem_cons.mp he with rfl | hmem
        · exact ⟨h1.le, h2.le, h3.le⟩
        · exact hs e hmem
      · rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
        subst hp
        exact hs
    · change p ∈ support ((pure (P.deriveMsgKeys mkSeed (some salt.toList)) :
          StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp MessageKeys).run s) at hp
      rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact hs

/-- **Unconditional `himpl` on the challenger tag `.inr sTag` of `pqPrfMkIface` (`mkReal`).** -/
theorem authChalBg_mkReal_inr {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (b : Bool) (mkSeed : Bytes) (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (sTag : ℕ+) (x : (pqPrfMkIface.dom (.inr sTag)).denote)
    (s : List (List.Vector UInt8 32 × MessageKeys)) (hs : MkCacheShort s)
    (p : (PrimBaseSpec + prfMsgKeysSpec).Range (pqPrfMkIface.enc (.inr sTag) x) ×
      List (List.Vector UInt8 32 × MessageKeys))
    (hp : p ∈ support ((mkReal P b mkSeed (pqPrfMkIface.enc (.inr sTag) x)).run s)) :
    fsWordAg w pqPrfMkIface (authChalBg w nAns) (.inr sTag) x
      (pqPrfMkIface.dec (.inr sTag) x p.1) := by
  let salt := SignalPqxdh.effectiveHkdfSaltBytes x
  change (@BitCodec.encode _ (msgKeysT.wordCodec w) (msgKeysV p.1)).length ≤ nAns
  cases b
  · change p ∈ support ((do
        let cache ← get
        match cache.find? (fun (s0, _) => s0 == salt) with
        | some (_, out) => return out
        | none =>
          let out ← liftM sampleMessageKeys80
          set ((salt, out) :: cache)
          return out :
        StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp MessageKeys).run s) at hp
    rw [StateT.run_bind, StateT.run_get, pure_bind] at hp
    rcases hf : s.find? (fun (s0, _) => s0 == salt) with _ | ⟨s0, out⟩ <;> rw [hf] at hp
    · rw [run_liftM_bind, mem_support_bind_iff] at hp
      obtain ⟨out, hout, hp'⟩ := hp
      rw [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
        support_pure, Set.mem_singleton_iff] at hp'
      subst hp'
      obtain ⟨h1, h2, h3⟩ := sampleMessageKeys80_lengths hout
      exact (msgKeysT_bits_le hw (msgKeysV out) h1.le h2.le h3.le).trans (by omega)
    · rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
      subst hp
      obtain ⟨h1, h2, h3⟩ := hs (s0, out) (List.mem_of_find?_eq_some hf)
      exact (msgKeysT_bits_le hw (msgKeysV out) h1 h2 h3).trans (by omega)
  · change p ∈ support ((pure (P.deriveMsgKeys mkSeed (some salt.toList)) :
        StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp MessageKeys).run s) at hp
    rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    obtain ⟨h1, h2, h3⟩ := deriveMsgKeys_lengths hP mkSeed (some salt.toList)
    exact (msgKeysT_bits_le hw (msgKeysV _) h1.le h2.le h3).trans (by omega)

/-- Cache invariant for `AdvTransfer.intReal`: every cached tag has at most `32` bytes. -/
@[expose] def IntCacheShort (cache : List (Bytes × Bytes)) : Prop :=
  ∀ e ∈ cache, e.2.length ≤ 32

theorem intCacheShort_nil : IntCacheShort [] := by simp [IntCacheShort]

/-- `intReal` preserves `IntCacheShort` on every query (`hinv` of `answersInSInv_capChalS`). -/
theorem intReal_preserves_short (P : Primitives) (b : Bool) (k : Bytes)
    (i : (ℕ ⊕ PrimQuery) ⊕ SignalPqxdh.PrfHmacQuery)
    (s : List (Bytes × Bytes)) (hs : IntCacheShort s)
    (p : (PrimBaseSpec + prfHmacSpec).Range i × List (Bytes × Bytes))
    (hp : p ∈ support ((intReal P b k i).run s)) :
    IntCacheShort p.2 := by
  rcases i with (n | q) | qprf
  · change p ∈ support ((StateT.lift (primBaseImpl P (.inl n))).run s) at hp
    rw [StateT.run_lift, mem_support_bind_iff] at hp
    obtain ⟨_, -, hp'⟩ := hp
    rw [support_pure, Set.mem_singleton_iff] at hp'
    subst hp'
    exact hs
  · change p ∈ support ((StateT.lift (primImpl P q)).run s) at hp
    rw [primImpl_eq_pure, StateT.run_lift, pure_bind, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact hs
  · cases qprf with | eval msg =>
    cases b
    · change p ∈ support ((do
          let cache ← get
          match cache.find? (fun (m, _) => m == msg) with
          | some (_, t) => return t
          | none =>
            let t ← liftM sampleBytes32
            set ((msg, t) :: cache)
            return t : StateT (List (Bytes × Bytes)) ProbComp Bytes).run s) at hp
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hp
      rcases hf : s.find? (fun (m, _) => m == msg) with _ | ⟨m0, t⟩ <;> rw [hf] at hp
      · rw [run_liftM_bind, mem_support_bind_iff] at hp
        obtain ⟨t, ht, hp'⟩ := hp
        rw [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
          support_pure, Set.mem_singleton_iff] at hp'
        subst hp'
        have hlen := (sampleBytes32_length ht).le
        intro e he
        rcases List.mem_cons.mp he with rfl | hmem
        · exact hlen
        · exact hs e hmem
      · rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
        subst hp
        exact hs
    · change p ∈ support ((pure (hmacSha256Ref P k msg) :
          StateT (List (Bytes × Bytes)) ProbComp Bytes).run s) at hp
      rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact hs

/-- **Unconditional `himpl` on the challenger tag `.inr mTag` of `pqPrfHmacIface` (`intReal`).** -/
theorem authChalBg_intReal_inr (P : Primitives) (b : Bool) (k : Bytes)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (mTag : ℕ+) (x : (pqPrfHmacIface.dom (.inr mTag)).denote)
    (s : List (Bytes × Bytes)) (hs : IntCacheShort s)
    (p : (PrimBaseSpec + prfHmacSpec).Range (pqPrfHmacIface.enc (.inr mTag) x) ×
      List (Bytes × Bytes))
    (hp : p ∈ support ((intReal P b k (pqPrfHmacIface.enc (.inr mTag) x)).run s)) :
    fsWordAg w pqPrfHmacIface (authChalBg w nAns) (.inr mTag) x
      (pqPrfHmacIface.dec (.inr mTag) x p.1) := by
  let msg : Bytes := x
  change (@BitCodec.encode _ ((PB (ℓ := 0) (Pt := Empty) 32).wordCodec w)
    (p.1 : Bytes)).length ≤ nAns
  cases b
  · change p ∈ support ((do
        let cache ← get
        match cache.find? (fun (m, _) => m == msg) with
        | some (_, t) => return t
        | none =>
          let t ← liftM sampleBytes32
          set ((msg, t) :: cache)
          return t : StateT (List (Bytes × Bytes)) ProbComp Bytes).run s) at hp
    rw [StateT.run_bind, StateT.run_get, pure_bind] at hp
    rcases hf : s.find? (fun (m, _) => m == msg) with _ | ⟨m0, t⟩ <;> rw [hf] at hp
    · rw [run_liftM_bind, mem_support_bind_iff] at hp
      obtain ⟨t, ht, hp'⟩ := hp
      rw [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
        support_pure, Set.mem_singleton_iff] at hp'
      subst hp'
      exact (pb_encode_bits_le hw 32 t 32 (sampleBytes32_length ht).le).trans (by omega)
    · rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact (pb_encode_bits_le hw 32 t 32 (hs (m0, t) (List.mem_of_find?_eq_some hf))).trans
        (by omega)
  · change p ∈ support ((pure (hmacSha256Ref P k msg) :
        StateT (List (Bytes × Bytes)) ProbComp Bytes).run s) at hp
    rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact (pb_encode_bits_le hw 32 _ 32 (hmacSha256Ref_length P k msg).le).trans (by omega)

/-- **Unconditional `himpl` on the challenger tags `.inr c` of `pqAuthSigAndDdhIface` (`gdhReal`).** -/
theorem authSigDdhBg_gdhReal_inr {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sc : Bytes)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (c : sigAndDdhOracle.Tag) (x : (pqAuthSigAndDdhIface.dom (.inr c)).denote)
    (u : (PrimBaseSpec + sigAndDdhSpec).Range (pqAuthSigAndDdhIface.enc (.inr c) x))
    (hu : u ∈ support (gdhReal P isValidDhTriple sc (pqAuthSigAndDdhIface.enc (.inr c) x))) :
    fsWordAg w pqAuthSigAndDdhIface (authSigDdhBg w nAns) (.inr c) x
      (pqAuthSigAndDdhIface.dec (.inr c) x u) := by
  rcases c with m | u0
  · let msg : Bytes := x
    let u' : Bytes := u
    have hu' : u' ∈ support (SignalPqxdh.sampleRandom64 >>= fun r => pure (P.sigSign sc msg r)) :=
      hu
    rw [mem_support_bind_iff] at hu'
    obtain ⟨r, -, hr⟩ := hu'
    rw [support_pure, Set.mem_singleton_iff] at hr
    change (@BitCodec.encode _ ((PB (ℓ := 0) (Pt := Empty) 64).wordCodec w) u').length ≤ nAns
    rw [hr]
    exact (pb_encode_bits_le hw 64 _ 64 (sigSign_length hP sc msg r).le).trans (by omega)
  · cases u0
    exact ddh_encode_le hw (u : Bool)

/-- **Unconditional stateful `himpl` on the challenger tags `.inr c` of `pqAuthSigAndDdhIface`
(`sigReal`).** -/
theorem authSigDdhBg_sigReal_inr {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sk : Bytes)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (c : sigAndDdhOracle.Tag) (x : (pqAuthSigAndDdhIface.dom (.inr c)).denote) (s : List Bytes)
    (p : (PrimBaseSpec + sigAndDdhSpec).Range (pqAuthSigAndDdhIface.enc (.inr c) x) × List Bytes)
    (hp : p ∈ support ((sigReal P isValidDhTriple sk (pqAuthSigAndDdhIface.enc (.inr c) x)).run s)) :
    fsWordAg w pqAuthSigAndDdhIface (authSigDdhBg w nAns) (.inr c) x
      (pqAuthSigAndDdhIface.dec (.inr c) x p.1) := by
  rcases c with m | u0
  · let msg : Bytes := x
    let p' : Bytes × List Bytes := p
    have hp' : p' ∈ support ((do
        let r ← liftM SignalPqxdh.sampleRandom64
        let sig := P.sigSign sk msg r
        modify (msg :: ·)
        return sig : StateT (List Bytes) ProbComp Bytes).run s) := hp
    rw [run_liftM_bind, mem_support_bind_iff] at hp'
    obtain ⟨r, -, hr⟩ := hp'
    rw [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at hr
    change (@BitCodec.encode _ ((PB (ℓ := 0) (Pt := Empty) 64).wordCodec w) p'.1).length ≤ nAns
    rw [hr]
    exact (pb_encode_bits_le hw 64 _ 64 (sigSign_length hP sk msg r).le).trans (by omega)
  · cases u0
    exact ddh_encode_le hw (p.1 : Bool)

end Challengers

/-! ## 7. Guarded whole-interface `AnswersInSInv` corollaries (`capChal` / `capChalS`) -/

section GuardedAnswersIn

variable {w nAns B_spqr B_pt B_ct : Nat}

/-- Domain-guarded `AnsPred` on `pqAuthPrimIface`: implies `fsWordAg … authBg` on `AuthDomShort`
queries and holds vacuously off `AuthDomShort` (avoiding the unsatisfiable unguarded AEAD/SPQR
quantifier while matching `fsWordAg` on every clamped reduction query). -/
@[expose] def authPrimAnsPred (w nAns B_spqr B_pt B_ct : Nat) : AnsPred pqAuthPrimIface :=
  fun g x y => AuthDomShort B_spqr B_pt B_ct g x → fsWordAg w pqAuthPrimIface (authBg w nAns) g x y

/-- Domain-guarded `AnsPred` on `pqPrfMkIface`. -/
@[expose] def authMkAnsPred (w nAns B_spqr B_pt B_ct : Nat) : AnsPred pqPrfMkIface :=
  fun g x y =>
    (match g, x with | .inl t, x' => AuthDomShort B_spqr B_pt B_ct t x' | .inr _, _ => True) →
      fsWordAg w pqPrfMkIface (authChalBg w nAns) g x y

/-- Domain-guarded `AnsPred` on `pqPrfHmacIface`. -/
@[expose] def authHmAnsPred (w nAns B_spqr B_pt B_ct : Nat) : AnsPred pqPrfHmacIface :=
  fun g x y =>
    (match g, x with | .inl t, x' => AuthDomShort B_spqr B_pt B_ct t x' | .inr _, _ => True) →
      fsWordAg w pqPrfHmacIface (authChalBg w nAns) g x y

/-- Domain-guarded `AnsPred` on `pqAuthSigAndDdhIface`. -/
@[expose] def authSigDdhAnsPred (w nAns B_spqr B_pt B_ct : Nat) : AnsPred pqAuthSigAndDdhIface :=
  fun g x y =>
    (match g, x with | .inl t, x' => AuthDomShort B_spqr B_pt B_ct t x' | .inr _, _ => True) →
      fsWordAg w pqAuthSigAndDdhIface (authSigDdhBg w nAns) g x y

theorem answersInSInv_authPrim {k : ℕ} {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBounded P B_spqr) (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (hB_spqr : 8 * w + 9 * (B_spqr + B_spqr) + 288 ≤ nAns)
    (hB_pt : 2 * w + 9 * (B_pt + 24) ≤ nAns) (hB_ct : 3 * w + 9 * B_ct ≤ nAns)
    (ps : Fin k → (ℕ ⊕ PrimQuery) → Bool) :
    AnswersInSInv (capChal ps (capDefault PrimBaseSpec) (primBaseImpl P) ∘ₛ
      wireBridge pqAuthPrimIface) (authPrimAnsPred w nAns B_spqr B_pt B_ct) (fun _ => True) := by
  refine answersInSInv_capChal ps (capDefault PrimBaseSpec) (primBaseImpl P) _
    (fun g x _ => authBg_default hw h12 h16 g x) (fun g x u hu hx => ?_)
  have heq : primBaseImpl P (pqAuthPrimIface.enc g x) = pure (primVal P (AuthPTag.enc g x)) :=
    primImpl_eq_pure P _
  rw [heq, support_pure, Set.mem_singleton_iff] at hu
  subst hu
  exact authBg_primVal_of_domShort hP hSpqr hw h12 h16 hB_spqr hB_pt hB_ct g x hx

theorem answersInSInv_mkReal {k : ℕ} {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBounded P B_spqr) (b : Bool) (mkSeed : Bytes)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (hB_spqr : 8 * w + 9 * (B_spqr + B_spqr) + 288 ≤ nAns)
    (hB_pt : 2 * w + 9 * (B_pt + 24) ≤ nAns) (hB_ct : 3 * w + 9 * B_ct ≤ nAns)
    (ps : Fin k → ((ℕ ⊕ PrimQuery) ⊕ SignalPqxdh.PrfMsgKeysQuery) → Bool) :
    AnswersInSInv (capChalS ps (capDefault (PrimBaseSpec + prfMsgKeysSpec)) (mkReal P b mkSeed) ∘ₛ
      wireBridge pqPrfMkIface) (authMkAnsPred w nAns B_spqr B_pt B_ct)
      (fun bs => MkCacheShort bs.2) := by
  refine answersInSInv_capChalS ps _ (mkReal P b mkSeed) _ MkCacheShort
    (mkReal_preserves_short P b mkSeed)
    (fun g x _ => authChalBg_mk_default hw h12 h16 g x)
    (fun g x s hs p hp hx => ?_)
  rcases g with t | sTag
  · have heq : (mkReal P b mkSeed (pqPrfMkIface.enc (.inl t) x)).run s =
        pure (primVal P (AuthPTag.enc t x), s) := by
      change (StateT.lift (primImpl P (AuthPTag.enc t x))).run s = _
      rw [primImpl_eq_pure, StateT.run_lift, pure_bind]
    rw [heq, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact authBg_primVal_of_domShort hP hSpqr hw h12 h16 hB_spqr hB_pt hB_ct t x hx
  · exact authChalBg_mkReal_inr hP b mkSeed hw h12 h16 sTag x s hs p hp

theorem answersInSInv_intReal {k : ℕ} {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBounded P B_spqr) (b : Bool) (key : Bytes)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (hB_spqr : 8 * w + 9 * (B_spqr + B_spqr) + 288 ≤ nAns)
    (hB_pt : 2 * w + 9 * (B_pt + 24) ≤ nAns) (hB_ct : 3 * w + 9 * B_ct ≤ nAns)
    (ps : Fin k → ((ℕ ⊕ PrimQuery) ⊕ SignalPqxdh.PrfHmacQuery) → Bool) :
    AnswersInSInv (capChalS ps (capDefault (PrimBaseSpec + prfHmacSpec)) (intReal P b key) ∘ₛ
      wireBridge pqPrfHmacIface) (authHmAnsPred w nAns B_spqr B_pt B_ct)
      (fun bs => IntCacheShort bs.2) := by
  refine answersInSInv_capChalS ps _ (intReal P b key) _ IntCacheShort
    (intReal_preserves_short P b key)
    (fun g x _ => authChalBg_hm_default hw h12 h16 g x)
    (fun g x s hs p hp hx => ?_)
  rcases g with t | mTag
  · have heq : (intReal P b key (pqPrfHmacIface.enc (.inl t) x)).run s =
        pure (primVal P (AuthPTag.enc t x), s) := by
      change (StateT.lift (primImpl P (AuthPTag.enc t x))).run s = _
      rw [primImpl_eq_pure, StateT.run_lift, pure_bind]
    rw [heq, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact authBg_primVal_of_domShort hP hSpqr hw h12 h16 hB_spqr hB_pt hB_ct t x hx
  · exact authChalBg_intReal_inr P b key hw h12 h16 mTag x s hs p hp

theorem answersInSInv_authGdhReal {k : ℕ} {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBounded P B_spqr) (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sc : Bytes)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (hB_spqr : 8 * w + 9 * (B_spqr + B_spqr) + 288 ≤ nAns)
    (hB_pt : 2 * w + 9 * (B_pt + 24) ≤ nAns) (hB_ct : 3 * w + 9 * B_ct ≤ nAns)
    (ps : Fin k → ((ℕ ⊕ PrimQuery) ⊕ (SignalPqxdh.SigQuery ⊕ SignalPqxdh.DdhQuery)) → Bool) :
    AnswersInSInv (capChal ps (capDefault (PrimBaseSpec + sigAndDdhSpec))
      (gdhReal P isValidDhTriple sc) ∘ₛ wireBridge pqAuthSigAndDdhIface)
      (authSigDdhAnsPred w nAns B_spqr B_pt B_ct) (fun _ => True) := by
  refine answersInSInv_capChal ps _ (gdhReal P isValidDhTriple sc) _
    (fun g x _ => authSigDdhBg_default hw h12 h16 g x) (fun g x u hu hx => ?_)
  rcases g with t | c
  · have heq : gdhReal P isValidDhTriple sc (pqAuthSigAndDdhIface.enc (.inl t) x) =
        pure (primVal P (AuthPTag.enc t x)) :=
      primImpl_eq_pure P _
    rw [heq, support_pure, Set.mem_singleton_iff] at hu
    subst hu
    exact authBg_primVal_of_domShort hP hSpqr hw h12 h16 hB_spqr hB_pt hB_ct t x hx
  · exact authSigDdhBg_gdhReal_inr hP isValidDhTriple sc hw h12 h16 c x u hu

theorem answersInSInv_authSigReal {k : ℕ} {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBounded P B_spqr) (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sk : Bytes)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (hB_spqr : 8 * w + 9 * (B_spqr + B_spqr) + 288 ≤ nAns)
    (hB_pt : 2 * w + 9 * (B_pt + 24) ≤ nAns) (hB_ct : 3 * w + 9 * B_ct ≤ nAns)
    (ps : Fin k → ((ℕ ⊕ PrimQuery) ⊕ (SignalPqxdh.SigQuery ⊕ SignalPqxdh.DdhQuery)) → Bool) :
    AnswersInSInv (capChalS ps (capDefault (PrimBaseSpec + sigAndDdhSpec))
      (sigReal P isValidDhTriple sk) ∘ₛ wireBridge pqAuthSigAndDdhIface)
      (authSigDdhAnsPred w nAns B_spqr B_pt B_ct) (fun _ => True) := by
  refine answersInSInv_capChalS ps _ (sigReal P isValidDhTriple sk) _ (fun _ => True)
    (fun _ _ _ _ _ => trivial)
    (fun g x _ => authSigDdhBg_default hw h12 h16 g x)
    (fun g x s _ p hp hx => ?_)
  rcases g with t | c
  · have heq : (sigReal P isValidDhTriple sk (pqAuthSigAndDdhIface.enc (.inl t) x)).run s =
        pure (primVal P (AuthPTag.enc t x), s) := by
      change (StateT.lift (primImpl P (AuthPTag.enc t x))).run s = _
      rw [primImpl_eq_pure, StateT.run_lift, pure_bind]
    rw [heq, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact authBg_primVal_of_domShort hP hSpqr hw h12 h16 hB_spqr hB_pt hB_ct t x hx
  · exact authSigDdhBg_sigReal_inr hP isValidDhTriple sk hw h12 h16 c x s p hp

end GuardedAnswersIn

end Computational.Proofs.WordRAM.Form1.PqAuthAnsBg
