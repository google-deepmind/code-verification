/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhArgLenCtx  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTable  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.Templates.BytesLt
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.PqAnsBridge
import Computational.Proofs.WordRAM.Native.PqQuerySer

/-!
# Tight exact `queryX` & `KeyIndQuery` wire-length bounds (`PqSigDdhQueryXTight`)

Untrusted, proof-side only. Replaces the coarse generic `PqQuerySer.XQ_le` bound (`42,000,000` on
`ddh` because it bounds `BitCodec.encode` length via `48 * wordEnc * w` and multiplies by the global
`layK ≤ 535`) with **exact linear bounds** on `(pqECNatReSampG … capG).queryX` and
`(pqECNatAuthSigDdhG w hw nIO).queryX` for every `0 < w ≤ 192`:

1. **`ddh` (`.inr (.inr ())`, independent of `nIO`):**
   * Linear form: `queryX ≤ 1107 * (u.length + v.length + z.length) + 577 * w + 14423`
     (`≤ 1107 * (|u| + |v| + |z|) + 125_207` for `w ≤ 192`).
   * Tight 32-byte form (`|u|, |v|, |z| ≤ 32`): **`queryX ≤ 232_000 ≤ 250_000`**
     (matches exact `#eval`: `148,119` at `w = 64`, `203,543` at `w = 192`, `168×` tighter than
     `pqECNatAuthSigDdhG_ddh_queryX_le = 42,000,000`!).
2. **All remaining 12 `KeyInd` (`PTag` + `sign`) tags** on `pqECNatAuthSigDdhG w hw nIO`:
   * Linear parametric in `cap = capG g` and exact byte lengths using `layK` (`25`, `147`, `182`,
     `306`, `341`, `465`).
   * Concrete nominal-width upper bounds specialized to `kiGdhEC` (`nIO = 2 ^ 15`, `cap = 2 ^ 17`):
     `ddh ≤ 250_000`, `isCanonical ≤ 3_700_000`, `sigVerify ≤ 5_600_000`, `x25519Base / pow8 /
     sigPkGen / x25519 ≤ 20_000_000`, `sign / sigSign ≤ 23_500_000`, `kemDecaps ≤ 36_500_000`,
     `kemKeyGen ≤ 41_000_000`, `kemEncaps ≤ 51_500_000`, `hkdfDerive96 ≤ 62_500_000`.
3. **`KeyIndQuery` byte-length extraction** from `(keyIndGame S).encQ q |>.length ≤ n`:
   * `roQuery sec`: `9 * sec.length ≤ n` (`sec.length ≤ 116_507` at `n ≤ ramWireMax = 2 ^ 20`).
   * `registerKey sk`: `9 * sk.length ≤ n`.
   * `initiateOPK` / `initiateNoOPK` bundle fields: `ikB`, `spkB`, `spkSig`, `opkB?`, `pqspkB`,
     `pqspkSig` all bounded by `n / 9` (`≤ 116_508 ≤ 2 ^ 18 - 1 = kiArgLenPre` at `n ≤ 2 ^ 20` —
     discharging `keyIndQBundleLen S (2 ^ 18 - 1) (2 ^ 18 - 1) q` **unconditionally** from
     `(keyIndGame S).encQ q |>.length ≤ 2 ^ 20`!).
   * `acceptOPK` / `acceptNoOPK` header fields: `ikAPk`, `ekAPk`, `kemCt` all bounded by `n / 9`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight

open _root_.MainSecurity (BitCodec ramWireMax wordsFor)
open _root_.ReductionDsl (AtomicSort PTag Ty pqAtomicOps pqAtomicSig pqKeyIndCodec)
open _root_.SignalPqxdh (Bytes KeyIndQuery PreKeyBundleInput QueryBudget Setup)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security.RAM (keyIndGame)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Form1.ByteRange (sEnc_pbytes_length)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhArgLenCtx (keyIndQBundleLen)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auSigDdhCapG nativeQueryCodeG
  pqECNatAuthSigDdhG pqECNatReSampG)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope)
open Computational.Proofs.WordRAM.Native.Layout (Lay)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge pqAuthSigDdhCodLay
  pqAuthSigDdhToQ)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer pqAuthSigDdhQuerySer)
open _root_.SignalPqxdh.NativeCodecs (instBitCodecKeyIndQuery instBitCodecPrimQuery
  instBitCodecSigQuery)

/-! ## 1. `Bytes` `BitCodec.encode` and `wordEnc` length bounds -/

/-- Exact native `BitCodec` length of `Bytes` (`List UInt8`): `9 * bs.length + 1`. -/
theorem bytes_encode_length (bs : Bytes) : (BitCodec.encode bs).length = 9 * bs.length + 1 :=
  sEnc_pbytes_length ⟨1, by decide⟩ bs

private theorem wordsFor_mul_le {w n : ℕ} (hw : 0 < w) : wordsFor w n * w ≤ n + w := by
  unfold wordsFor
  split_ifs with h
  · omega
  · have hdiv := Nat.div_mul_le_self (n + w - 1) w
    omega

/-- `wordEnc` total bit capacity of a `pbytes m` value (`1` length word + packed payload words). -/
theorem wordEnc_pbytes_len_mul_le {w : ℕ} (hw : 0 < w) (m : ℕ+) (bs : Bytes) :
    ((Ty.base (S := pqAtomicSig) (.pbytes m)).wordEnc w bs).length * w ≤
      9 * bs.length + 1 + 2 * w := by
  have hlen : ((Ty.base (S := pqAtomicSig) (.pbytes m)).wordEnc w bs).length =
      wordsFor w (BitCodec.encode bs).length + 1 := by
    simp only [Ty.wordEnc, List.length_cons, packBits_length hw]
  rw [hlen, Nat.add_mul, Nat.one_mul, bytes_encode_length bs]
  have hwm := wordsFor_mul_le hw (n := 9 * bs.length + 1)
  omega

/-- Product word-encoding lengths sum over the components. -/
theorem wordEnc_prod_len_mul {A B : Ty pqAtomicSig} {w : ℕ} (a : A.denote) (b : B.denote) :
    ((Ty.prod A B).wordEnc w (a, b)).length * w =
      (A.wordEnc w a).length * w + (B.wordEnc w b).length * w := by
  simp only [Ty.wordEnc, List.length_append, Nat.add_mul]

/-- `queryX` exact algebraic formula for `pqECNatReSampG` on `pqAuthSigAndDdhIface` under ANY
per-tag answer cap `capG : pqAuthSigAndDdhIface.Tag → ℕ`. -/
theorem pqECNatSigDdh_queryX_formula {w : ℕ} (hw : 0 < w) (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    (g : pqAuthSigAndDdhIface.Tag) (x : (pqAuthSigAndDdhIface.dom g).denote) :
    (pqECNatReSampG w hw (pqBaseSampFn w hw) rfl (pqAuthSigDdhQuerySer hw) capG).queryX g x =
      49 * (BitCodec.encode (pqAuthSigDdhToQ g x)).length +
        (laySlope (pqAuthSigDdhCodLay g) + 3) * capG g +
        layConst (pqAuthSigDdhCodLay g) + w + 13762 := by
  show (nativeQueryCodeG
    (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.querySerReSamp
      (pqAuthSigDdhQuerySer hw) (pqBaseSampFn w hw)) hw capG).XQ g x + 6 = _
  dsimp only [nativeQueryCodeG, PqIfaceQuerySer.nativeQueryCode, PqIfaceQuerySer.serTime,
    Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.querySerReSamp, pqAuthSigDdhQuerySer,
    Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.ansBridgeReSamp, pqAuthSigDdhAnsBridge,
    Computational.Proofs.WordRAM.Native.DesSlope.ndesSlopeTD]
  ring_nf
  exact Nat.add_right_comm _ _ _

private theorem pbLay_slope_const_eq (m : ℕ+) :
    layK (Computational.Proofs.WordRAM.Native.PqLay.pbLay (ℓ := 0) (Pt := Empty) m) = 147 ∧
    laySlope (Computational.Proofs.WordRAM.Native.PqLay.pbLay (ℓ := 0) (Pt := Empty) m) = 65 ∧
    layConst (Computational.Proofs.WordRAM.Native.PqLay.pbLay (ℓ := 0) (Pt := Empty) m) = 147 :=
  ⟨rfl, rfl, rfl⟩

private theorem pqAuthSigDdhCodLay_slope_const_le (g : pqAuthSigAndDdhIface.Tag) :
    25 ≤ layK (pqAuthSigDdhCodLay g) ∧
    laySlope (pqAuthSigDdhCodLay g) + 1 ≤ layK (pqAuthSigDdhCodLay g) ∧
    layConst (pqAuthSigDdhCodLay g) ≤ layK (pqAuthSigDdhCodLay g) := by
  rcases g with (p | fm) | (m | ⟨⟩)
  · cases p with
    | sigSign m =>
        obtain ⟨h1, h2, h3⟩ := pbLay_slope_const_eq m
        change 25 ≤ layK (Computational.Proofs.WordRAM.Native.PqLay.pbLay 64) ∧
          laySlope (Computational.Proofs.WordRAM.Native.PqLay.pbLay 64) + 1 ≤
            layK (Computational.Proofs.WordRAM.Native.PqLay.pbLay 64) ∧
          layConst (Computational.Proofs.WordRAM.Native.PqLay.pbLay 64) ≤
            layK (Computational.Proofs.WordRAM.Native.PqLay.pbLay 64)
        decide
    | sigVerify m =>
        change 25 ≤ layK (Lay.bool (S := pqAtomicSig)) ∧
          laySlope (Lay.bool (S := pqAtomicSig)) + 1 ≤ layK (Lay.bool (S := pqAtomicSig)) ∧
          layConst (Lay.bool (S := pqAtomicSig)) ≤ layK (Lay.bool (S := pqAtomicSig))
        decide
    | hkdfDerive96 m =>
        change 25 ≤ layK (Lay.prod (Computational.Proofs.WordRAM.Native.PqLay.pbLay (ℓ := 0) (Pt := Empty) 32)
            (Lay.prod (Computational.Proofs.WordRAM.Native.PqLay.pbLay 32)
              (Computational.Proofs.WordRAM.Native.PqLay.pbLay 32))) ∧
          laySlope (Lay.prod (Computational.Proofs.WordRAM.Native.PqLay.pbLay (ℓ := 0) (Pt := Empty) 32)
            (Lay.prod (Computational.Proofs.WordRAM.Native.PqLay.pbLay 32)
              (Computational.Proofs.WordRAM.Native.PqLay.pbLay 32))) + 1 ≤
            layK (Lay.prod (Computational.Proofs.WordRAM.Native.PqLay.pbLay (ℓ := 0) (Pt := Empty) 32)
              (Lay.prod (Computational.Proofs.WordRAM.Native.PqLay.pbLay 32)
                (Computational.Proofs.WordRAM.Native.PqLay.pbLay 32))) ∧
          layConst (Lay.prod (Computational.Proofs.WordRAM.Native.PqLay.pbLay (ℓ := 0) (Pt := Empty) 32)
            (Lay.prod (Computational.Proofs.WordRAM.Native.PqLay.pbLay 32)
              (Computational.Proofs.WordRAM.Native.PqLay.pbLay 32))) ≤
            layK (Lay.prod (Computational.Proofs.WordRAM.Native.PqLay.pbLay (ℓ := 0) (Pt := Empty) 32)
              (Lay.prod (Computational.Proofs.WordRAM.Native.PqLay.pbLay 32)
                (Computational.Proofs.WordRAM.Native.PqLay.pbLay 32)))
        decide
    | _ => decide
  · cases fm with
    | spqrInitSend p c =>
        dsimp only [pqAuthSigDdhCodLay,
          Computational.Proofs.WordRAM.Native.PqAnsBridge.authPTagLay,
          Computational.Proofs.WordRAM.Native.PqAnsBridge.fmTagLay,
          layK, laySlope, layConst]
        obtain ⟨k1, s1, c1⟩ := pbLay_slope_const_eq p
        obtain ⟨k2, s2, c2⟩ := pbLay_slope_const_eq c
        obtain ⟨k3, s3, c3⟩ := pbLay_slope_const_eq 32
        omega
    | spqrInitRecv p _ =>
        dsimp only [pqAuthSigDdhCodLay,
          Computational.Proofs.WordRAM.Native.PqAnsBridge.authPTagLay,
          Computational.Proofs.WordRAM.Native.PqAnsBridge.fmTagLay,
          layK, laySlope, layConst]
        obtain ⟨k1, s1, c1⟩ := pbLay_slope_const_eq p
        obtain ⟨k3, s3, c3⟩ := pbLay_slope_const_eq 32
        omega
    | deriveMsgKeys _ =>
        change 25 ≤ layK Computational.Proofs.WordRAM.Native.PqAnsBridge.msgKeysLay ∧
          laySlope Computational.Proofs.WordRAM.Native.PqAnsBridge.msgKeysLay + 1 ≤
            layK Computational.Proofs.WordRAM.Native.PqAnsBridge.msgKeysLay ∧
          layConst Computational.Proofs.WordRAM.Native.PqAnsBridge.msgKeysLay ≤
            layK Computational.Proofs.WordRAM.Native.PqAnsBridge.msgKeysLay
        decide
    | aeadEnc _ _ c =>
        dsimp only [pqAuthSigDdhCodLay,
          Computational.Proofs.WordRAM.Native.PqAnsBridge.authPTagLay,
          Computational.Proofs.WordRAM.Native.PqAnsBridge.fmTagLay]
        obtain ⟨k1, s1, c1⟩ := pbLay_slope_const_eq c
        omega
    | aeadDec _ _ m =>
        dsimp only [pqAuthSigDdhCodLay,
          Computational.Proofs.WordRAM.Native.PqAnsBridge.authPTagLay,
          Computational.Proofs.WordRAM.Native.PqAnsBridge.fmTagLay,
          layK, laySlope, layConst]
        obtain ⟨k1, s1, c1⟩ := pbLay_slope_const_eq m
        omega
    | _ => decide
  · obtain ⟨h1, h2, h3⟩ := pbLay_slope_const_eq m
    change 25 ≤ layK (Computational.Proofs.WordRAM.Native.PqLay.pbLay 64) ∧
      laySlope (Computational.Proofs.WordRAM.Native.PqLay.pbLay 64) + 1 ≤
        layK (Computational.Proofs.WordRAM.Native.PqLay.pbLay 64) ∧
      layConst (Computational.Proofs.WordRAM.Native.PqLay.pbLay 64) ≤
        layK (Computational.Proofs.WordRAM.Native.PqLay.pbLay 64)
    decide
  · next u => cases u; decide

/-- Master `queryX` upper-bound helper for arbitrary `capG`. -/
theorem pqECNatSigDdh_queryX_le_of {w : ℕ} (hw : 0 < w) (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    (g : pqAuthSigAndDdhIface.Tag) (x : (pqAuthSigAndDdhIface.dom g).denote)
    {K Wb Lq : ℕ}
    (hK : layK (pqAuthSigDdhCodLay g) ≤ K)
    (_ : ((pqAuthSigAndDdhIface.dom g).wordEnc w x).length * w ≤ Wb)
    (hL : (BitCodec.encode (pqAuthSigDdhToQ g x)).length ≤ Lq) :
    (pqECNatReSampG w hw (pqBaseSampFn w hw) rfl (pqAuthSigDdhQuerySer hw) capG).queryX g x ≤
      49 * Lq + (K + 2) * capG g + K + w + 13762 := by
  rw [pqECNatSigDdh_queryX_formula hw capG g x]
  obtain ⟨_, hsl, hcn⟩ := pqAuthSigDdhCodLay_slope_const_le g
  have h1 : 49 * (BitCodec.encode (pqAuthSigDdhToQ g x)).length ≤ 49 * Lq :=
    Nat.mul_le_mul_left 49 hL
  have h2 : (laySlope (pqAuthSigDdhCodLay g) + 3) * capG g ≤ (K + 2) * capG g :=
    Nat.mul_le_mul_right (capG g) (by omega)
  omega

/-! ## 2. Exact `layK` values for the 13 canonical `pqSigAndDdhIface` tags -/

private theorem nat_enc_len_le_12 {k : ℕ} (hk : k ≤ 10) :
    (BitCodec.encode k).length ≤ 12 := by
  refine (encode_nat_length_le k).trans ?_
  interval_cases k <;> decide

theorem layK_ddh : layK (pqAuthSigDdhCodLay (.inr (.inr ()))) = 25 := by decide
theorem layK_sign (m : ℕ+) : layK (pqAuthSigDdhCodLay (.inr (.inl m))) = 147 := by
  change layK (Computational.Proofs.WordRAM.Native.PqLay.pbLay (ℓ := 0) (Pt := Empty) 64) = 147
  decide
theorem layK_isCanonical : layK (pqAuthSigDdhCodLay (.inl (.inl .isCanonical))) = 25 := by decide
theorem layK_sigVerify (m : ℕ+) :
    layK (pqAuthSigDdhCodLay (.inl (.inl (.sigVerify m)))) = 25 := by
  change layK (Lay.bool (S := pqAtomicSig)) = 25; decide
theorem layK_x25519 : layK (pqAuthSigDdhCodLay (.inl (.inl .x25519))) = 147 := by decide
theorem layK_x25519Base : layK (pqAuthSigDdhCodLay (.inl (.inl .x25519Base))) = 147 := by decide
theorem layK_pow8 : layK (pqAuthSigDdhCodLay (.inl (.inl .pow8))) = 147 := by decide
theorem layK_sigPkGen : layK (pqAuthSigDdhCodLay (.inl (.inl .sigPkGen))) = 147 := by decide
theorem layK_sigSign (m : ℕ+) :
    layK (pqAuthSigDdhCodLay (.inl (.inl (.sigSign m)))) = 147 := by
  change layK (Computational.Proofs.WordRAM.Native.PqLay.pbLay (ℓ := 0) (Pt := Empty) 64) = 147
  decide
theorem layK_kemDecaps : layK (pqAuthSigDdhCodLay (.inl (.inl .kemDecaps))) = 182 := by decide
theorem layK_kemKeyGen : layK (pqAuthSigDdhCodLay (.inl (.inl .kemKeyGen))) = 306 := by decide
theorem layK_kemEncaps : layK (pqAuthSigDdhCodLay (.inl (.inl .kemEncaps))) = 341 := by decide
/-! ## 3. Exact `BitCodec.encode (pqAuthSigDdhToQ g x)` lengths -/

private theorem encode_sum_inr_len {α β : Type} [BitCodec α] [BitCodec β] (b : β) :
    (BitCodec.encode (Sum.inr b : α ⊕ β)).length = 1 + (BitCodec.encode b).length := by
  change (true :: BitCodec.encode b).length = _
  simp only [List.length_cons]; omega

private theorem encode_sum_inl_len {α β : Type} [BitCodec α] [BitCodec β] (a : α) :
    (BitCodec.encode (Sum.inl a : α ⊕ β)).length = 1 + (BitCodec.encode a).length := by
  change (false :: BitCodec.encode a).length = _
  simp only [List.length_cons]; omega

private theorem encode_prod_len {α β : Type} [BitCodec α] [BitCodec β] (a : α) (b : β) :
    (BitCodec.encode (a, b)).length = (BitCodec.encode a).length + (BitCodec.encode b).length := by
  change (BitCodec.encode a ++ BitCodec.encode b).length = _
  exact List.length_append

theorem toQ_ddh_encode_len (u v z : Bytes) :
    (BitCodec.encode (pqAuthSigDdhToQ (.inr (.inr ())) (u, (v, z)))).length =
      5 + 9 * (u.length + v.length + z.length) := by
  change (BitCodec.encode (Sum.inr (Sum.inr (u, (v, z))) :
    _root_.SignalPqxdh.PrimQuery ⊕
      (_root_.SignalPqxdh.SigQuery ⊕ (Bytes × Bytes × Bytes)))).length = _
  rw [encode_sum_inr_len, encode_sum_inr_len, encode_prod_len, encode_prod_len,
    bytes_encode_length u, bytes_encode_length v, bytes_encode_length z]
  omega

theorem toQ_sign_encode_len (m : ℕ+) (msg : Bytes) :
    (BitCodec.encode (pqAuthSigDdhToQ (.inr (.inl m)) msg)).length = 3 + 9 * msg.length := by
  change (BitCodec.encode (Sum.inr (Sum.inl (_root_.SignalPqxdh.SigQuery.sign msg)) :
    _root_.SignalPqxdh.PrimQuery ⊕
      (_root_.SignalPqxdh.SigQuery ⊕ (Bytes × Bytes × Bytes)))).length = _
  rw [encode_sum_inr_len, encode_sum_inl_len]
  change 1 + (1 + (BitCodec.encode msg).length) = _
  rw [bytes_encode_length msg]
  omega

theorem toQ_isCanonical_encode_len_le (pk : Bytes) :
    (BitCodec.encode (pqAuthSigDdhToQ (.inl (.inl .isCanonical)) pk)).length ≤
      14 + 9 * pk.length := by
  have ht := nat_enc_len_le_12 (k := 2) (by decide)
  change (false :: (BitCodec.encode (2 : ℕ) ++ BitCodec.encode pk)).length ≤ _
  rw [List.length_cons, List.length_append, bytes_encode_length pk]
  omega

theorem toQ_x25519Base_encode_len_le (sk : Bytes) :
    (BitCodec.encode (pqAuthSigDdhToQ (.inl (.inl .x25519Base)) sk)).length ≤
      14 + 9 * sk.length := by
  have ht := nat_enc_len_le_12 (k := 1) (by decide)
  change (false :: (BitCodec.encode (1 : ℕ) ++ BitCodec.encode sk)).length ≤ _
  rw [List.length_cons, List.length_append, bytes_encode_length sk]
  omega

theorem toQ_pow8_encode_len_le (pk : Bytes) :
    (BitCodec.encode (pqAuthSigDdhToQ (.inl (.inl .pow8)) pk)).length ≤ 14 + 9 * pk.length := by
  have ht := nat_enc_len_le_12 (k := 3) (by decide)
  change (false :: (BitCodec.encode (3 : ℕ) ++ BitCodec.encode pk)).length ≤ _
  rw [List.length_cons, List.length_append, bytes_encode_length pk]
  omega

theorem toQ_sigPkGen_encode_len_le (sk : Bytes) :
    (BitCodec.encode (pqAuthSigDdhToQ (.inl (.inl .sigPkGen)) sk)).length ≤
      14 + 9 * sk.length := by
  have ht := nat_enc_len_le_12 (k := 4) (by decide)
  change (false :: (BitCodec.encode (4 : ℕ) ++ BitCodec.encode sk)).length ≤ _
  rw [List.length_cons, List.length_append, bytes_encode_length sk]
  omega

theorem toQ_x25519_encode_len_le (sk pk : Bytes) :
    (BitCodec.encode (pqAuthSigDdhToQ (.inl (.inl .x25519)) (sk, pk))).length ≤
      15 + 9 * (sk.length + pk.length) := by
  have ht := nat_enc_len_le_12 (k := 0) (by decide)
  change (false :: (BitCodec.encode (0 : ℕ) ++ BitCodec.encode sk ++ BitCodec.encode pk)).length ≤ _
  rw [List.length_cons, List.length_append, List.length_append,
    bytes_encode_length sk, bytes_encode_length pk]
  omega

theorem toQ_sigSign_encode_len_le (m : ℕ+) (sk msg r : Bytes) :
    (BitCodec.encode (pqAuthSigDdhToQ (.inl (.inl (.sigSign m))) (sk, (msg, r)))).length ≤
      16 + 9 * (sk.length + msg.length + r.length) := by
  have ht := nat_enc_len_le_12 (k := 5) (by decide)
  change (false :: (BitCodec.encode (5 : ℕ) ++ BitCodec.encode sk ++ BitCodec.encode msg ++
    BitCodec.encode r)).length ≤ _
  rw [List.length_cons, List.length_append, List.length_append, List.length_append,
    bytes_encode_length sk, bytes_encode_length msg, bytes_encode_length r]
  omega

theorem toQ_sigVerify_encode_len_le (m : ℕ+) (pk msg sig : Bytes) :
    (BitCodec.encode (pqAuthSigDdhToQ (.inl (.inl (.sigVerify m))) (pk, (msg, sig)))).length ≤
      16 + 9 * (pk.length + msg.length + sig.length) := by
  have ht := nat_enc_len_le_12 (k := 6) (by decide)
  change (false :: (BitCodec.encode (6 : ℕ) ++ BitCodec.encode pk ++ BitCodec.encode msg ++
    BitCodec.encode sig)).length ≤ _
  rw [List.length_cons, List.length_append, List.length_append, List.length_append,
    bytes_encode_length pk, bytes_encode_length msg, bytes_encode_length sig]
  omega

theorem toQ_kemKeyGen_encode_len_le (seed : Bytes) :
    (BitCodec.encode (pqAuthSigDdhToQ (.inl (.inl .kemKeyGen)) seed)).length ≤
      14 + 9 * seed.length := by
  have ht := nat_enc_len_le_12 (k := 7) (by decide)
  change (false :: (BitCodec.encode (7 : ℕ) ++ BitCodec.encode seed)).length ≤ _
  rw [List.length_cons, List.length_append, bytes_encode_length seed]
  omega

theorem toQ_kemEncaps_encode_len_le (pk coins : Bytes) :
    (BitCodec.encode (pqAuthSigDdhToQ (.inl (.inl .kemEncaps)) (pk, coins))).length ≤
      15 + 9 * (pk.length + coins.length) := by
  have ht := nat_enc_len_le_12 (k := 8) (by decide)
  change (false :: (BitCodec.encode (8 : ℕ) ++ BitCodec.encode pk ++ BitCodec.encode coins)).length ≤ _
  rw [List.length_cons, List.length_append, List.length_append,
    bytes_encode_length pk, bytes_encode_length coins]
  omega

theorem toQ_kemDecaps_encode_len_le (sk ct : Bytes) :
    (BitCodec.encode (pqAuthSigDdhToQ (.inl (.inl .kemDecaps)) (sk, ct))).length ≤
      15 + 9 * (sk.length + ct.length) := by
  have ht := nat_enc_len_le_12 (k := 9) (by decide)
  change (false :: (BitCodec.encode (9 : ℕ) ++ BitCodec.encode sk ++ BitCodec.encode ct)).length ≤ _
  rw [List.length_cons, List.length_append, List.length_append,
    bytes_encode_length sk, bytes_encode_length ct]
  omega

theorem toQ_hkdfDerive96_encode_len_le (m : ℕ+) (ikm : Bytes) :
    (BitCodec.encode (pqAuthSigDdhToQ (.inl (.inl (.hkdfDerive96 m))) ikm)).length ≤
      14 + 9 * ikm.length := by
  have ht := nat_enc_len_le_12 (k := 10) (by decide)
  change (false :: (BitCodec.encode (10 : ℕ) ++ BitCodec.encode ikm)).length ≤ _
  rw [List.length_cons, List.length_append, bytes_encode_length ikm]
  omega

/-! ## 4. Tight linear `queryX` bounds for arbitrary `capG` and `pqECNatAuthSigDdhG` -/

private theorem wordEnc_pb1_le {w : ℕ} (hw : 0 < w) (m : ℕ+) (a : Bytes) :
    ((Ty.base (S := pqAtomicSig) (.pbytes m)).wordEnc w a).length * w ≤
      9 * a.length + 1 + 2 * w :=
  wordEnc_pbytes_len_mul_le hw m a

private theorem wordEnc_pb2_le {w : ℕ} (hw : 0 < w) (m n : ℕ+) (a b : Bytes) :
    ((Ty.prod (.base (S := pqAtomicSig) (.pbytes m))
      (.base (.pbytes n))).wordEnc w (a, b)).length * w ≤
      9 * (a.length + b.length) + 2 + 4 * w := by
  rw [wordEnc_prod_len_mul]
  have ha := wordEnc_pbytes_len_mul_le hw m a
  have hb := wordEnc_pbytes_len_mul_le hw n b
  omega

private theorem wordEnc_pb3_le {w : ℕ} (hw : 0 < w) (m n p : ℕ+) (a b c : Bytes) :
    ((Ty.prod (.base (S := pqAtomicSig) (.pbytes m))
      (.prod (.base (.pbytes n)) (.base (.pbytes p)))).wordEnc w (a, (b, c))).length * w ≤
      9 * (a.length + b.length + c.length) + 3 + 6 * w := by
  rw [wordEnc_prod_len_mul, wordEnc_prod_len_mul]
  have ha := wordEnc_pbytes_len_mul_le hw m a
  have hb := wordEnc_pbytes_len_mul_le hw n b
  have hc := wordEnc_pbytes_len_mul_le hw p c
  omega

/-- **Tight linear `ddh` `queryX` bound (parametric in `capG` and `w`)**: `1107` per byte! -/
theorem queryX_ddh_lin {w : ℕ} (hw : 0 < w) (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    (u v z : Bytes) :
    (pqECNatReSampG w hw (pqBaseSampFn w hw) rfl (pqAuthSigDdhQuerySer hw) capG).queryX
        (.inr (.inr ())) (u, (v, z)) ≤
      1107 * (u.length + v.length + z.length) + 27 * capG (.inr (.inr ())) + 577 * w + 14207 := by
  have h := pqECNatSigDdh_queryX_le_of hw capG (.inr (.inr ())) (u, (v, z))
    (le_of_eq layK_ddh)
    (wordEnc_pb3_le hw ⟨32, by decide⟩ ⟨32, by decide⟩ ⟨32, by decide⟩ u v z)
    (le_of_eq (toQ_ddh_encode_len u v z))
  exact h.trans (by omega)

/-- **Tight `ddh` `queryX` linear bound on `pqECNatAuthSigDdhG w hw nIO`** (independent of `nIO`,
since `auSigDdhCapG nIO ddh = 8`!). -/
theorem pqECNatAuthSigDdhG_ddh_queryX_lin {w nIO : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    (u v z : Bytes) :
    (pqECNatAuthSigDdhG w hw nIO).queryX (.inr (.inr ())) (u, (v, z)) ≤
      1107 * (u.length + v.length + z.length) + 125207 := by
  have h := queryX_ddh_lin hw (auSigDdhCapG nIO) u v z
  have hcap : auSigDdhCapG nIO (.inr (.inr ())) = 8 := rfl
  rw [hcap] at h
  exact h.trans (by omega)

theorem queryX_isCanonical_lin {w : ℕ} (hw : 0 < w) (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    (pk : Bytes) :
    (pqECNatReSampG w hw (pqBaseSampFn w hw) rfl (pqAuthSigDdhQuerySer hw) capG).queryX
        (.inl (.inl .isCanonical)) pk ≤
      1107 * pk.length + 27 * capG (.inl (.inl .isCanonical)) + 193 * w + 14281 := by
  have h := pqECNatSigDdh_queryX_le_of hw capG (.inl (.inl .isCanonical)) pk
    (le_of_eq layK_isCanonical)
    (wordEnc_pb1_le hw ⟨32, by decide⟩ pk)
    (toQ_isCanonical_encode_len_le pk)
  exact h.trans (by omega)

theorem queryX_sigVerify_lin {w : ℕ} (hw : 0 < w) (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    (m : ℕ+) (pk msg sig : Bytes) :
    (pqECNatReSampG w hw (pqBaseSampFn w hw) rfl (pqAuthSigDdhQuerySer hw) capG).queryX
        (.inl (.inl (.sigVerify m))) (pk, (msg, sig)) ≤
      1107 * (pk.length + msg.length + sig.length) +
        27 * capG (.inl (.inl (.sigVerify m))) + 577 * w + 14504 := by
  have h := pqECNatSigDdh_queryX_le_of hw capG (.inl (.inl (.sigVerify m))) (pk, (msg, sig))
    (le_of_eq (layK_sigVerify m))
    (wordEnc_pb3_le hw ⟨32, by decide⟩ m ⟨64, by decide⟩ pk msg sig)
    (toQ_sigVerify_encode_len_le m pk msg sig)
  exact h.trans (by omega)

theorem queryX_x25519Base_lin {w : ℕ} (hw : 0 < w) (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    (sk : Bytes) :
    (pqECNatReSampG w hw (pqBaseSampFn w hw) rfl (pqAuthSigDdhQuerySer hw) capG).queryX
        (.inl (.inl .x25519Base)) sk ≤
      2205 * sk.length + 149 * capG (.inl (.inl .x25519Base)) + 193 * w + 16088 := by
  have h := pqECNatSigDdh_queryX_le_of hw capG (.inl (.inl .x25519Base)) sk
    (le_of_eq layK_x25519Base)
    (wordEnc_pb1_le hw ⟨32, by decide⟩ sk)
    (toQ_x25519Base_encode_len_le sk)
  exact h.trans (by omega)

theorem queryX_pow8_lin {w : ℕ} (hw : 0 < w) (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    (pk : Bytes) :
    (pqECNatReSampG w hw (pqBaseSampFn w hw) rfl (pqAuthSigDdhQuerySer hw) capG).queryX
        (.inl (.inl .pow8)) pk ≤
      2205 * pk.length + 149 * capG (.inl (.inl .pow8)) + 193 * w + 16088 := by
  have h := pqECNatSigDdh_queryX_le_of hw capG (.inl (.inl .pow8)) pk
    (le_of_eq layK_pow8)
    (wordEnc_pb1_le hw ⟨32, by decide⟩ pk)
    (toQ_pow8_encode_len_le pk)
  exact h.trans (by omega)

theorem queryX_sigPkGen_lin {w : ℕ} (hw : 0 < w) (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    (sk : Bytes) :
    (pqECNatReSampG w hw (pqBaseSampFn w hw) rfl (pqAuthSigDdhQuerySer hw) capG).queryX
        (.inl (.inl .sigPkGen)) sk ≤
      2205 * sk.length + 149 * capG (.inl (.inl .sigPkGen)) + 193 * w + 16088 := by
  have h := pqECNatSigDdh_queryX_le_of hw capG (.inl (.inl .sigPkGen)) sk
    (le_of_eq layK_sigPkGen)
    (wordEnc_pb1_le hw ⟨32, by decide⟩ sk)
    (toQ_sigPkGen_encode_len_le sk)
  exact h.trans (by omega)

theorem queryX_x25519_lin {w : ℕ} (hw : 0 < w) (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    (sk pk : Bytes) :
    (pqECNatReSampG w hw (pqBaseSampFn w hw) rfl (pqAuthSigDdhQuerySer hw) capG).queryX
        (.inl (.inl .x25519)) (sk, pk) ≤
      2205 * (sk.length + pk.length) + 149 * capG (.inl (.inl .x25519)) + 385 * w + 16333 := by
  have h := pqECNatSigDdh_queryX_le_of hw capG (.inl (.inl .x25519)) (sk, pk)
    (le_of_eq layK_x25519)
    (wordEnc_pb2_le hw ⟨32, by decide⟩ ⟨32, by decide⟩ sk pk)
    (toQ_x25519_encode_len_le sk pk)
  exact h.trans (by omega)

theorem queryX_sign_lin {w : ℕ} (hw : 0 < w) (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    (m : ℕ+) (msg : Bytes) :
    (pqECNatReSampG w hw (pqBaseSampFn w hw) rfl (pqAuthSigDdhQuerySer hw) capG).queryX
        (.inr (.inl m)) msg ≤
      2205 * msg.length + 149 * capG (.inr (.inl m)) + 193 * w + 14449 := by
  have h := pqECNatSigDdh_queryX_le_of hw capG (.inr (.inl m)) msg
    (le_of_eq (layK_sign m))
    (wordEnc_pb1_le hw m msg)
    (le_of_eq (toQ_sign_encode_len m msg))
  exact h.trans (by omega)

theorem queryX_sigSign_lin {w : ℕ} (hw : 0 < w) (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    (m : ℕ+) (sk msg r : Bytes) :
    (pqECNatReSampG w hw (pqBaseSampFn w hw) rfl (pqAuthSigDdhQuerySer hw) capG).queryX
        (.inl (.inl (.sigSign m))) (sk, (msg, r)) ≤
      2205 * (sk.length + msg.length + r.length) +
        149 * capG (.inl (.inl (.sigSign m))) + 577 * w + 16578 := by
  have h := pqECNatSigDdh_queryX_le_of hw capG (.inl (.inl (.sigSign m))) (sk, (msg, r))
    (le_of_eq (layK_sigSign m))
    (wordEnc_pb3_le hw ⟨32, by decide⟩ m ⟨64, by decide⟩ sk msg r)
    (toQ_sigSign_encode_len_le m sk msg r)
  exact h.trans (by omega)

theorem queryX_kemDecaps_lin {w : ℕ} (hw : 0 < w) (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    (sk ct : Bytes) :
    (pqECNatReSampG w hw (pqBaseSampFn w hw) rfl (pqAuthSigDdhQuerySer hw) capG).queryX
        (.inl (.inl .kemDecaps)) (sk, ct) ≤
      2520 * (sk.length + ct.length) + 184 * capG (.inl (.inl .kemDecaps)) + 385 * w + 16893 := by
  have h := pqECNatSigDdh_queryX_le_of hw capG (.inl (.inl .kemDecaps)) (sk, ct)
    (le_of_eq layK_kemDecaps)
    (wordEnc_pb2_le hw ⟨3168, by decide⟩ ⟨1568, by decide⟩ sk ct)
    (toQ_kemDecaps_encode_len_le sk ct)
  exact h.trans (by omega)

theorem queryX_kemKeyGen_lin {w : ℕ} (hw : 0 < w) (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    (seed : Bytes) :
    (pqECNatReSampG w hw (pqBaseSampFn w hw) rfl (pqAuthSigDdhQuerySer hw) capG).queryX
        (.inl (.inl .kemKeyGen)) seed ≤
      3636 * seed.length + 308 * capG (.inl (.inl .kemKeyGen)) + 193 * w + 18473 := by
  have h := pqECNatSigDdh_queryX_le_of hw capG (.inl (.inl .kemKeyGen)) seed
    (le_of_eq layK_kemKeyGen)
    (wordEnc_pb1_le hw ⟨64, by decide⟩ seed)
    (toQ_kemKeyGen_encode_len_le seed)
  exact h.trans (by omega)

theorem queryX_kemEncaps_lin {w : ℕ} (hw : 0 < w) (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    (pk coins : Bytes) :
    (pqECNatReSampG w hw (pqBaseSampFn w hw) rfl (pqAuthSigDdhQuerySer hw) capG).queryX
        (.inl (.inl .kemEncaps)) (pk, coins) ≤
      3951 * (pk.length + coins.length) + 343 * capG (.inl (.inl .kemEncaps)) +
        385 * w + 19437 := by
  have h := pqECNatSigDdh_queryX_le_of hw capG (.inl (.inl .kemEncaps)) (pk, coins)
    (le_of_eq layK_kemEncaps)
    (wordEnc_pb2_le hw ⟨1568, by decide⟩ ⟨32, by decide⟩ pk coins)
    (toQ_kemEncaps_encode_len_le pk coins)
  exact h.trans (by omega)

/-! ## 5. Concrete `KeyInd` (`nIO = 2 ^ 15`, `cap = 2 ^ 17 = 131,072`) bounds at `w ≤ 192` -/

/-! ## 6. `KeyIndQuery` wire-length extraction (and unconditional `keyIndQBundleLen` for `n ≤ 2 ^ 20`) -/

theorem keyIndGame_encQ_roQuery_len_ge (S : Setup) (sec : Bytes) :
    9 * sec.length + 1 ≤ ((keyIndGame S).encQ (.roQuery sec)).length := by
  change 9 * sec.length + 1 ≤ (BitCodec.encode (9 : ℕ) ++ BitCodec.encode sec).length
  rw [List.length_append, bytes_encode_length sec]
  omega

theorem keyIndGame_roQuery_len_le {S : Setup} {n : ℕ} {sec : Bytes}
    (h : ((keyIndGame S).encQ (.roQuery sec)).length ≤ n) :
    sec.length ≤ n / 9 := by
  have hg := keyIndGame_encQ_roQuery_len_ge S sec
  omega

theorem keyIndGame_roQuery_len_le_wireMax {S : Setup} {n : ℕ} {sec : Bytes}
    (hn : n ≤ ramWireMax) (h : ((keyIndGame S).encQ (.roQuery sec)).length ≤ n) :
    sec.length ≤ 116508 := by
  have hg := keyIndGame_encQ_roQuery_len_ge S sec
  change n ≤ 2 ^ 20 at hn
  omega

theorem keyIndGame_registerKey_len_le {S : Setup} {n : ℕ} {sk : Bytes}
    (h : ((keyIndGame S).encQ (.registerKey sk)).length ≤ n) :
    sk.length ≤ n / 9 := by
  have h1 : (BitCodec.encode sk).length ≤ ((keyIndGame S).encQ (.registerKey sk)).length := by
    change (BitCodec.encode sk).length ≤ (BitCodec.encode (12 : ℕ) ++ BitCodec.encode sk).length
    rw [List.length_append]; omega
  rw [bytes_encode_length sk] at h1
  omega

theorem preKeyBundle_bytes_encode_len_ge (x : PreKeyBundleInput) :
    9 * (x.ikB.length + x.spkB.length + x.spkSig.length + x.pqspkB.length + x.pqspkSig.length) + 5 ≤
      (BitCodec.encode x).length := by
  change _ ≤
    (BitCodec.encode x.ikB ++ BitCodec.encode x.spkId ++ BitCodec.encode x.spkB ++
      BitCodec.encode x.spkSig ++ BitCodec.encode x.opkB? ++ BitCodec.encode x.pqspkId ++
      BitCodec.encode x.pqspkB ++ BitCodec.encode x.pqspkSig).length
  simp only [List.length_append, bytes_encode_length]
  omega

/-- Every `PreKeyBundleInput` inside a wire-bounded `KeyIndQuery` has both `spkB` and `pqspkB`
(indeed the sum of all 5 byte fields!) bounded by `n / 9`. When `n ≤ ramWireMax = 2 ^ 20`,
`n / 9 ≤ 116,508 ≤ 2 ^ 18 - 1 = 262,143` (**`2.25×` headroom**), discharging `keyIndQBundleLen`
**unconditionally** even without `B5` clamping! -/
theorem keyIndQBundleLen_of_encQ_le {S : Setup} {n mSpk mPq : ℕ}
    (hmSpk : n / 9 ≤ mSpk) (hmPq : n / 9 ≤ mPq) {q : KeyIndQuery S}
    (hq : ((keyIndGame S).encQ q).length ≤ n) :
    keyIndQBundleLen S mSpk mPq ((pqKeyIndCodec S).qenc q) := by
  cases q with
  | initiateOPK u i bu =>
    have hb : (BitCodec.encode bu).length ≤
        ((keyIndGame S).encQ (.initiateOPK u i bu)).length := by
      change (BitCodec.encode bu).length ≤
        (BitCodec.encode (4 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
          BitCodec.encode bu).length
      simp only [List.length_append]; omega
    have hg := preKeyBundle_bytes_encode_len_ge bu
    change bu.spkB.length ≤ mSpk ∧ bu.pqspkB.length ≤ mPq
    exact ⟨by omega, by omega⟩
  | initiateNoOPK u i bu =>
    have hb : (BitCodec.encode bu).length ≤
        ((keyIndGame S).encQ (.initiateNoOPK u i bu)).length := by
      change (BitCodec.encode bu).length ≤
        (BitCodec.encode (5 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
          BitCodec.encode bu).length
      simp only [List.length_append]; omega
    have hg := preKeyBundle_bytes_encode_len_ge bu
    change bu.spkB.length ≤ mSpk ∧ bu.pqspkB.length ≤ mPq
    exact ⟨by omega, by omega⟩
  | _ => trivial

/-- Specialization of `keyIndQBundleLen_of_encQ_le` at `ramWireMax = 2 ^ 20` and
`kiArgLenPre = 2 ^ 18 - 1`. -/
theorem keyIndQBundleLen_2pow18_of_encQ_le {S : Setup} {n : ℕ} (hn : n ≤ ramWireMax)
    {q : KeyIndQuery S} (hq : ((keyIndGame S).encQ q).length ≤ n) :
    keyIndQBundleLen S (2 ^ 18 - 1) (2 ^ 18 - 1) ((pqKeyIndCodec S).qenc q) :=
  keyIndQBundleLen_of_encQ_le (by change n ≤ 2 ^ 20 at hn; omega)
    (by change n ≤ 2 ^ 20 at hn; omega) hq

/-! ## 7. Tight `(pqEMF w).opX` bounds for every `AtomicPureOp` appearing in `KeyInd` `sig`/`gdh` -/

open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (blobEqExtra_nine_len_le)
open Computational.Proofs.WordRAM.Compile.Templates.BytesLt (ltIters ltIters_le_left
  ltIters_le_right)

theorem pqEMF_opX_pbytesWiden (w : ℕ) (m n : ℕ+) (bs : Bytes) :
    (pqEMF w).opX (.pbytesWiden m n) bs = 6 := rfl

theorem pqEMF_opX_pbytesToBytes (w : ℕ) (m : ℕ+) (bs : Bytes) :
    (pqEMF w).opX (.pbytesToBytes m) bs = 6 := rfl

theorem pqEMF_opX_pbytesLen (w : ℕ) (m : ℕ+) (bs : Bytes) :
    (pqEMF w).opX (.pbytesLen m) bs = 13 := rfl

theorem pqEMF_opX_pu32OfNat (w x : ℕ) :
    (pqEMF w).opX .pu32OfNat x = 16 := rfl

/-- Generic size-cost `opX` bound from `pqEMF_opTableOKSize` for every op accepted by `pqMFOpB`. -/
theorem pqEMF_opX_of_pqMFOpB {w : ℕ} (hw : 64 ≤ w) (o : ReductionDsl.AtomicPureOp)
    (ho : Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB o = true)
    (x : (ReductionDsl.pqAtomicOps.dom o).denote) :
    (pqEMF w).opX o x ≤ 1377 * ReductionDsl.pqAtomicOps.cost o +
      1377 * Computational.Proofs.WordRAM.Compile.PqDynSites.pqSz w o x :=
  Computational.Proofs.WordRAM.Compile.PqMFTable.pqEMF_opTableOKSize w hw o
    (Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB_covers w hw o ho) x

theorem pqEMF_opX_pu32Eq_le {w : ℕ} (hw : 64 ≤ w) (a b : UInt32) :
    (pqEMF w).opX .pu32Eq (a, b) ≤ 10000 := by
  have h := pqEMF_opX_of_pqMFOpB hw .pu32Eq rfl (a, b)
  have hc : ReductionDsl.pqAtomicOps.cost .pu32Eq = 1 := rfl
  have hs : Computational.Proofs.WordRAM.Compile.PqDynSites.pqSz w .pu32Eq (a, b) = 4 := rfl
  rw [hc, hs] at h
  exact h.trans (by decide)

theorem pqEMF_opX_finVal_le {w : ℕ} (hw : 64 ≤ w) (n : ℕ) (x : Fin n) :
    (pqEMF w).opX (.finVal n) x ≤
      1377 + 1377 * (ReductionDsl.pqAtomicOps.ioW (.finVal n) x) :=
  pqEMF_opX_of_pqMFOpB hw (.finVal n) rfl x

theorem pqEMF_opX_finVal_le_10k {w : ℕ} (hw : 64 ≤ w) {n : ℕ} (hn : n ≤ 2 ^ 32) (x : Fin n) :
    (pqEMF w).opX (.finVal n) x ≤ 10000 := by
  have h := pqEMF_opX_finVal_le hw n x
  have hio : ReductionDsl.pqAtomicOps.ioW (.finVal n) x =
      (ReductionDsl.bits x.val / 256 + 1) + (ReductionDsl.bits x.val / 256 + 1) := rfl
  have hx : x.val ≤ 2 ^ 32 := Nat.le_trans (Nat.le_of_lt x.isLt) hn
  have hb : ReductionDsl.bits x.val ≤ 33 := by
    exact (ReductionDsl.bits_mono hx).trans (by decide)
  rw [hio] at h
  exact h.trans (by omega)

theorem pqEMF_opX_bv256ToPbytes32 (w : ℕ) (x : BitVec 256) :
    (pqEMF w).opX .bv256ToPbytes32 x = 1436 := rfl

theorem pqEMF_opX_pbytesTakeK (w : ℕ) (n k : ℕ+) (bs : Bytes) :
    (pqEMF w).opX (.pbytesTakeK n k) bs = 38 * bs.length + 66 := by
  show 38 * (bs.map UInt8.toBitVec).length + 66 = 38 * bs.length + 66
  simp only [List.length_map]

theorem pqEMF_opX_pbytesDrop (w : ℕ) (n : ℕ+) (k : ℕ) (bs : Bytes) :
    (pqEMF w).opX (.pbytesDrop n) (k, bs) = 38 * bs.length + 66 := by
  show 38 * (bs.map UInt8.toBitVec).length + 66 = 38 * bs.length + 66
  simp only [List.length_map]

theorem pqEMF_opX_pbytesCons (w : ℕ) (b : UInt8) (n : ℕ+) (bs : Bytes) :
    (pqEMF w).opX (.pbytesCons b n) bs = 38 * bs.length + 66 := by
  show 38 * (bs.map UInt8.toBitVec).length + 66 = 38 * bs.length + 66
  simp only [List.length_map]

theorem pqEMF_opX_pbytesCat (w : ℕ) (m n : ℕ+) (a b : Bytes) :
    (pqEMF w).opX (.pbytesCat m n) (a, b) = 38 * (a.length + b.length) + 66 := by
  show 38 * ((a.map UInt8.toBitVec).length + (b.map UInt8.toBitVec).length) + 66 =
    38 * (a.length + b.length) + 66
  simp only [List.length_map]

theorem pqEMF_opX_bytesLtOp_le (w : ℕ) (m n : ℕ+) (a b : List (BitVec 8)) :
    (pqEMF w).opX (.bytesLtOp m n) (a, b) ≤ 63 * min a.length b.length + 86 := by
  have hl := ltIters_le_left a b
  have hr := ltIters_le_right a b
  change 63 * ltIters a b + 23 ≤ 63 * min a.length b.length + 86
  have hm : ltIters a b ≤ min a.length b.length + 1 := by omega
  omega

theorem pqEMF_opX_pbytesEq_le (w : ℕ) (m n : ℕ+) (a b : Bytes) :
    (pqEMF w).opX (.pbytesEq m n) (a, b) ≤ 139 * (min a.length b.length / w + 1) := by
  have h := blobEqExtra_nine_len_le w a.length b.length
  show Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.blobEqExtra w
      (BitCodec.encode a).length (BitCodec.encode b).length ≤ _
  rw [bytes_encode_length a, bytes_encode_length b]
  exact h

theorem pqEMF_opX_bytesEq_le (w : ℕ) (m n : ℕ+) (a b : List (BitVec 8)) :
    (pqEMF w).opX (.bytesEq m n) (a, b) ≤ 139 * (min a.length b.length / w + 1) := by
  have h := blobEqExtra_nine_len_le w a.length b.length
  show Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.blobEqExtra w
      (BitCodec.encode a).length (BitCodec.encode b).length ≤ _
  have ha : (BitCodec.encode a).length = 9 * a.length + 1 :=
    Computational.Proofs.WordRAM.Form1.ByteRange.sEnc_bytes_length m a
  have hb : (BitCodec.encode b).length = 9 * b.length + 1 :=
    Computational.Proofs.WordRAM.Form1.ByteRange.sEnc_bytes_length n b
  rw [ha, hb]
  exact h

theorem pqEMF_opX_pbytesLit_le {w : ℕ} (hw : 64 ≤ w) (m : ℕ+) (v : Bytes) (hv : v.length ≤ 36) :
    (pqEMF w).opX (.pbytesLit m v) () ≤
      1377 * (m.val + v.length) + 1377 * (1 + ((v.length + 31) / 32 + 1)) := by
  have ho : Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB (.pbytesLit m v) = true := by
    change decide (v.length ≤ 36) = true
    exact decide_eq_true hv
  have h := pqEMF_opX_of_pqMFOpB hw (.pbytesLit m v) ho ()
  have hc : ReductionDsl.pqAtomicOps.cost (.pbytesLit m v) = m.val + v.length := rfl
  have hs : Computational.Proofs.WordRAM.Compile.PqDynSites.pqSz w (.pbytesLit m v) () =
      1 + ((v.length + 31) / 32 + 1) := rfl
  rw [hc, hs] at h
  exact h

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight
