/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8SimBridge  -- proof-setup: allow-public-import Fig8ROutBound, Fig8RMatch, fig8SmRTSer, and fig8StepTS appear in exported statements
public import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg  -- proof-setup: allow-public-import fsCertAns appears in exported statements
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import fsChalAnsA_at and fsCapNat appear in exported statements
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import sharedWF_fs, fsAnsCap, and NatLeavesLt appear in exported statements
public import Computational.Proofs.SessionCostedFig8.BundlesAdapters  -- proof-setup: allow-public-import fig8AdaptR and fig8SrcRT appear in exported statements
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.DslWordCodecProofs

/-!
# `#47 redFSAuth` output post-conditions (`Session/RedFSAuthPosts`, C7B-FS)

**Not trusted.** Converts the `FsG Pt ℓ` challenger answer predicate `fsCertAns`
(`fsChalAnsA_at w (fig8PrimCap ℓ) (fsAnsCap ℓ q n) fsCapNat`, or any parametric `capTag` /
`sharedWF_fs`) and local `redFSAuth` expression invariants into `Fig8RMatch` and serialized
output bit-length bounds on `fig8SmRTSer w`.

* **§1 Parametric `Fig8ROutBoundAt` & `Fig8ROutBound26`**: arm-0 widening alignment with
  `origin/swarat/ch-c7b` (`6fe4eaab19`, widening arm 0 from `48 * ℓ + 2 ^ 25` to
  `48 * ℓ + 2 ^ 26`) without editing `Fig8SimBridge.lean`. Every `Fig8ROutBound26` reply already
  satisfies `fig8SmRTSerBound w r ≤ fig8StepTS ℓ w n q` (because `fig8StepTS` has term
  `96 * (48 * ℓ + 2 ^ 26)`).
* **§2 Raw `BitCodec.encode` length lemmas**: exact lengths for `ℕ` (`< 2 ^ b`), `Header Pt`,
  `Fig8C Pt` (`Header Pt × lct`), `SM.RecvResult` vs `FSAEAD.ReceiveResult` (including masking
  the plaintext to `none`), `RatchetSenderState`, `RatchetReceiverState`, `CKA.DDH.State`, and
  `PartyState` (summing over `[0 .. s.tcur]`).
* **§3 `fsCertAns` / `fsChalAnsA_at` / `sharedWF_fs` projections**: all 6 `FSAEADTag`s
  (`.tr`, `.ch`, `.cs`, `.cr`, `.dl`, `.ij`), lifting `FSAEAD` oracle replies straight to
  `Fig8ROutBound26` / `Fig8ROutBound` (note arm 1 `.dl`/`.ij` and arm 2 `.cr` ALREADY land
  directly in `Fig8SimBridge.Fig8ROutBound` without widening!).
* **§4 `Fig8RMatch` & `fig8AdaptR` transfer**: closes `Fig8RMatch t (fig8AdaptR …)` and
  `Fig8ROutBoundAt` for all 5 `Fig8G` arms (`tr`, `ch`, `dl`, `ij`, `cr`).
* **§5 Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`) witnesses**.
-/

public section

set_option autoImplicit false

open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM (RecvResult)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8G FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWordWindow)
open ReductionDsl (FSAEADTag PlainT ckaStOfV ckaStT fig8CtOfV fig8CtT fig8SmCodec fig8StOfV
  fig8StT fsRecvStOfV fsRecvStT fsRrDec fsSendStOfV fsSendStT fsaeadHeaderIface lctOfV lctT
  lpubOfV lpubT smRrDec smRrT)

namespace Computational.Proofs.WordRAM.Session.RedFSAuthPosts

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_prod_length)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fig8AdaptR fig8SrcRT)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length)
open Computational.Proofs.WordRAM.DslWordCodecProofs (natToBits_length_le_of_lt)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat fsChalAnsA_at
  sharedWF_fs_imp_fsChalAnsA_at)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch fig8RMatch_inl_none
  fig8SmRTSer fig8SmRTSer_bits_arm0 fig8SmRTSer_bits_arm1 fig8SmRTSer_bits_arm2)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8PrimCap)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound fig8ROutBound_inl_none
  fig8ROutBound_inr_inl_none fig8ROutBound_inr_inr_none fig8RMatch_inr_inl_none
  fig8RMatch_inr_inr_none fig8StepTS)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsCertAns)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (fig8SmRTSerBound)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsHdrAnsBack fsHdrAnsFwd fsHdrToQ)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt fsAnsCap sharedWF_fs)

/-! ## §1. Parametric `Fig8ROutBoundAt` & widened arm-0 `Fig8ROutBound26` -/

section BoundDefs

/-- Parametric per-arm bit-length bound on `(fig8SmRTSer w).bits r`. -/
@[expose] def Fig8ROutBoundAt {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (cap0 cap1 cap2 w : ℕ) : (fig8SmCodec ℓ Pt).R.denote → Prop
  | .inl ct? =>
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl ct?)).length ≤ cap0
  | .inr (.inl rr?) =>
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl rr?))).length ≤ cap1
  | .inr (.inr st?) =>
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr st?))).length ≤ cap2

/-- Monotonicity of `Fig8ROutBoundAt` in the three arm caps. -/
theorem Fig8ROutBoundAt.mono {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {cap0 cap1 cap2 cap0' cap1' cap2' w : ℕ} {r : (fig8SmCodec ℓ Pt).R.denote}
    (h0 : cap0 ≤ cap0') (h1 : cap1 ≤ cap1') (h2 : cap2 ≤ cap2')
    (h : Fig8ROutBoundAt cap0 cap1 cap2 w r) :
    Fig8ROutBoundAt cap0' cap1' cap2' w r := by
  match r, h with
  | .inl _, h => exact h.trans h0
  | .inr (.inl _), h => exact h.trans h1
  | .inr (.inr _), h => exact h.trans h2

/-- Widened `Fig8ROutBound` with arm 0 = `48 * ℓ + 2 ^ 26`, matching
`origin/swarat/ch-c7b` (`6fe4eaab19`, `Fig8SimBridge.lean:106`). -/
@[expose] def Fig8ROutBound26 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w n q : ℕ) :
    (fig8SmCodec ℓ Pt).R.denote → Prop :=
  Fig8ROutBoundAt (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2)) w

theorem fig8ROutBound_iff_at {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w n q : ℕ)
    (r : (fig8SmCodec ℓ Pt).R.denote) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q r ↔
      Fig8ROutBoundAt (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26)
        (48 * ℓ + 2 ^ 28 * (q + 2)) w r := by
  match r with
  | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl

theorem fig8ROutBound_to_26 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w n q : ℕ}
    {r : (fig8SmCodec ℓ Pt).R.denote} (h : Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q r) :
    Fig8ROutBound26 (ℓ := ℓ) (Pt := Pt) w n q r :=
  (fig8ROutBound_iff_at w n q r).mp h

/-- `Fig8ROutBound26` already satisfies the exact `fig8StepTS` serialization-time bound used by
`Fig8SimBridge` (because `48 * (48 * ℓ + 2 ^ 26) ≤ 96 * (48 * ℓ + 2 ^ 26)`). -/
theorem Fig8ROutBound26.tSerBound_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w n q : ℕ}
    {r : (fig8SmCodec ℓ Pt).R.denote} (h : Fig8ROutBound26 (ℓ := ℓ) (Pt := Pt) w n q r) :
    fig8SmRTSerBound (ℓ := ℓ) (Pt := Pt) w r ≤ fig8StepTS ℓ w n q := by
  match r, h with
  | .inl _, h =>
      dsimp only [fig8SmRTSerBound, fig8StepTS]
      have hm := Nat.mul_le_mul_left 48 h
      omega
  | .inr (.inl _), h =>
      dsimp only [fig8SmRTSerBound, fig8StepTS]
      have hm := Nat.mul_le_mul_left 48 h
      omega
  | .inr (.inr _), h =>
      dsimp only [fig8SmRTSerBound, fig8StepTS]
      have hm := Nat.mul_le_mul_left (9 * w + 160) h
      have hd : 2 * (9 * w + 160) * (48 * ℓ + 2 ^ 28 * (q + 2)) =
          2 * ((9 * w + 160) * (48 * ℓ + 2 ^ 28 * (q + 2))) := Nat.mul_assoc _ _ _
      omega

theorem Fig8ROutBound26.bits_length_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w n q : ℕ}
    {r : (fig8SmCodec ℓ Pt).R.denote} (h : Fig8ROutBound26 (ℓ := ℓ) (Pt := Pt) w n q r) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r).length ≤
      2 * n + 48 * ℓ + 2 ^ 28 * (q + 2) := by
  match r, h with
  | .inl _, h => exact h.trans (by omega)
  | .inr (.inl _), h => exact h.trans (by omega)
  | .inr (.inr _), h => exact h.trans (by omega)

theorem fig8ROutBound26_inl_none {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w n q : ℕ) :
    Fig8ROutBound26 (ℓ := ℓ) (Pt := Pt) w n q (.inl none) :=
  fig8ROutBound_to_26 (fig8ROutBound_inl_none w n q)

/-- Arm-0 `Fig8ROutBoundAt` from `BitCodec.encode` length. -/
theorem fig8ROutBoundAt_arm0_of_len {ℓ w cap0 cap1 cap2 : ℕ} {Pt : Type} [BitCodec Pt]
    (ct? : Option (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : (BitCodec.encode (ct?.map fig8CtOfV)).length ≤ cap0) :
    Fig8ROutBoundAt (ℓ := ℓ) (Pt := Pt) cap0 cap1 cap2 w (.inl ct?) := by
  show ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl ct?)).length ≤ cap0
  rw [fig8SmRTSer_bits_arm0]
  exact h

/-- Arm-1 `Fig8ROutBoundAt` from `BitCodec.encode` length. -/
theorem fig8ROutBoundAt_arm1_of_len {ℓ w cap0 cap1 cap2 : ℕ} {Pt : Type} [BitCodec Pt]
    (rr? : Option (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)).denote)
    (h : (BitCodec.encode (rr?.map (smRrDec fun (pv, m) => (lpubOfV pv, m)))).length ≤ cap1) :
    Fig8ROutBoundAt (ℓ := ℓ) (Pt := Pt) cap0 cap1 cap2 w (.inr (.inl rr?)) := by
  show ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl rr?))).length ≤ cap1
  rw [fig8SmRTSer_bits_arm1]
  exact h

/-- Arm-2 `Fig8ROutBoundAt` from `BitCodec.encode` length. -/
theorem fig8ROutBoundAt_arm2_of_len {ℓ w cap0 cap1 cap2 : ℕ} {Pt : Type} [BitCodec Pt]
    (st? : Option (fig8StT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : (BitCodec.encode (st?.map fig8StOfV)).length ≤ cap2) :
    Fig8ROutBoundAt (ℓ := ℓ) (Pt := Pt) cap0 cap1 cap2 w (.inr (.inr st?)) := by
  show ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr st?))).length ≤ cap2
  rw [fig8SmRTSer_bits_arm2]
  exact h

/-- Direct `Fig8ROutBound` on arm 1 for `some (.inl ())` (rejected delivery/injection). -/
theorem fig8ROutBound_arm1_rejected {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some (.inl ())))) := by
  show ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some (.inl ()))))).length ≤ _
  rw [fig8SmRTSer_bits_arm1]
  have h1 : (BitCodec.encode (some (RecvResult.rejected :
      RecvResult (LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)))).length = 2 := rfl
  rw [Option.map_some]
  change (BitCodec.encode (some (RecvResult.rejected :
      RecvResult (LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)))).length ≤ _
  omega

end BoundDefs

/-! ## §2. Exact `BitCodec.encode` length bounds -/

section BitCodecLengths

/-- If `k < 2 ^ b`, the self-delimiting encoding `BitCodec.encode k` has at most `2 * b + 2` bits. -/
theorem encode_nat_length_le_of_lt_pow {k b : ℕ} (hk : k < 2 ^ b) :
    (BitCodec.encode k).length ≤ 2 * b + 2 := by
  rw [encode_nat_length]
  have hnb := natToBits_length_le_of_lt b k hk
  omega

/-- Exact `Option` encoding length formulas. -/
theorem encode_option_none_length (α : Type) [BitCodec α] :
    (BitCodec.encode (none : Option α)).length = 1 := rfl

theorem encode_option_some_length {α : Type} [BitCodec α] (a : α) :
    (BitCodec.encode (some a)).length = (BitCodec.encode a).length + 1 := by
  change (true :: BitCodec.encode a).length = _
  simp only [List.length_cons]

theorem encode_option_length_le {α : Type} [BitCodec α] (o : Option α) {B : ℕ}
    (h : ∀ a, o = some a → (BitCodec.encode a).length ≤ B) :
    (BitCodec.encode o).length ≤ B + 1 := by
  cases o with
  | none => rw [encode_option_none_length]; omega
  | some a => rw [encode_option_some_length]; have := h a rfl; omega

/-- Length of `BitCodec.encode` on a `List α`: `1 + ∑ x ∈ xs, (1 + |encode x|)`. -/
theorem encode_list_length_eq {α : Type} [BitCodec α] (xs : List α) :
    (BitCodec.encode xs).length =
      xs.foldr (fun x acc => (BitCodec.encode x).length + 1 + acc) 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change (true :: (BitCodec.encode x ++ BitCodec.encode xs)).length = _
      simp only [List.length_cons, List.length_append, List.foldr_cons]
      rw [ih]
      omega

theorem encode_list_length_le_sum {α : Type} [BitCodec α] (xs : List α) :
    (BitCodec.encode xs).length =
      1 + xs.length + (xs.map fun x => (BitCodec.encode x).length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change (true :: (BitCodec.encode x ++ BitCodec.encode xs)).length = _
      simp only [List.length_cons, List.length_append, List.map_cons, List.sum_cons]
      omega

theorem encode_list_length_le_uniform {α : Type} [BitCodec α] (xs : List α) (c : ℕ)
    (h : ∀ x ∈ xs, (BitCodec.encode x).length ≤ c) :
    (BitCodec.encode xs).length ≤ 1 + xs.length * (c + 1) := by
  induction xs with
  | nil => change 1 ≤ 1 + 0 * (c + 1); omega
  | cons x xs ih =>
      have hx := h x (by simp)
      have hxs := ih (fun y hy => h y (by simp [hy]))
      change (true :: (BitCodec.encode x ++ BitCodec.encode xs)).length ≤ _
      simp only [List.length_cons, List.length_append]
      nlinarith

theorem encode_bitVec_length {m : ℕ} (v : BitVec m) :
    (BitCodec.encode v).length = m := by
  change (List.ofFn fun i : Fin m => v.getLsbD i.val).length = m
  simp

theorem encode_bytes_length (bs : List (BitVec 8)) :
    (BitCodec.encode bs).length = 1 + 9 * bs.length := by
  rw [encode_list_length_le_sum]
  have hsum : (bs.map fun x : BitVec 8 => (BitCodec.encode x).length).sum = 8 * bs.length := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, encode_bitVec_length, ih]
        omega
  omega

/-- Prepending `hdr : ℕ × Option Pt` to `lct` inside `some (hdr, lct)` adds exactly
`|encode hdr.1| + |encode hdr.2|` bits compared to `some lct`. -/
theorem encode_opt_fig8Ct_length_eq {Pt : Type} [BitCodec Pt]
    (hdr : CryptoGames.SM.Construction.Header Pt)
    (e : ℕ × LibsignalCiphertextWithSalt32) :
    (BitCodec.encode (some (hdr, e))).length =
      (BitCodec.encode hdr.1).length + (BitCodec.encode hdr.2).length +
        (BitCodec.encode (some e)).length := by
  rw [encode_option_some_length, encode_option_some_length, encode_prod_length]
  dsimp only
  rw [encode_prod_length]
  omega

/-- Length of `BitCodec.encode` on `Salt32` (`List.Vector (BitVec 8) 32`): exactly `256` bits. -/
theorem encode_salt32_length (v : CryptoGames.Ratchet.LibsignalInst.Salt32) :
    (BitCodec.encode v).length = 256 := by
  have hgen : ∀ (n : ℕ) (xs : List (BitVec 8)), xs.length = n →
      (xs.flatMap (fun b => BitCodec.encode b)).length = 8 * n := by
    intro n xs hlen
    induction xs generalizing n with
    | nil => cases hlen; rfl
    | cons x xs ih =>
        cases n with
        | zero => cases hlen
        | succ n =>
            simp only [List.flatMap_cons, List.length_append, encode_bitVec_length]
            have := ih n (by simp at hlen; exact hlen)
            omega
  change (v.toList.flatMap (fun b => BitCodec.encode b)).length = 256
  rw [hgen 32 v.toList v.2]

/-- Concrete upper bound on `(BitCodec.encode (some (hdr, lctOfV lv))).length` for a locally
constructed or oracle-supplied `lct` (`lv = (i, ((cBytes, mac64), salt256))`). -/
theorem encode_opt_lct_length_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (lv : (lctT (ℓ := ℓ) (Pt := Pt)).denote) :
    (BitCodec.encode (some (lctOfV (ℓ := ℓ) (Pt := Pt) lv))).length =
      1 + (BitCodec.encode lv.1).length + (1 + 9 * lv.2.1.1.length) + 64 + 256 := by
  rcases lv with ⟨idx, ⟨bytes, mac⟩, salt⟩
  rw [encode_option_some_length]
  dsimp only [lctOfV, ReductionDsl.wireSaltCtOfV]
  rw [encode_prod_length]
  dsimp only
  rw [encode_prod_length]
  dsimp only
  rw [encode_prod_length]
  dsimp only
  rw [encode_bytes_length, encode_bitVec_length, encode_salt32_length]
  omega

/-- Encoding length of `RatchetSenderState (BitVec 256)`. -/
theorem encode_fsSendSt_length (ss : RatchetSenderState (BitVec 256)) :
    (BitCodec.encode ss).length = 256 + (BitCodec.encode ss.lastIndex).length := by
  change (BitCodec.encode (ss.chainKey, ss.lastIndex)).length = _
  rw [encode_prod_length, encode_bitVec_length]

/-- Encoding length of `RatchetReceiverState (BitVec 256) (BitVec 256)`. -/
theorem encode_fsRecvSt_length (rs : RatchetReceiverState (BitVec 256) (BitVec 256)) :
    (BitCodec.encode rs).length =
      256 + (BitCodec.encode rs.lastIndex).length + (BitCodec.encode rs.skippedKeys).length := by
  change (BitCodec.encode (rs.chainKey, rs.lastIndex, rs.skippedKeys)).length = _
  rw [encode_prod_length]
  dsimp only
  rw [encode_prod_length, encode_bitVec_length]
  dsimp only
  omega

/-- Upper bound on `BitCodec.encode rs` when `rs.lastIndex < 2 ^ b` and every skipped-key
index satisfies `k < 2 ^ b`. -/
theorem encode_fsRecvSt_length_le (rs : RatchetReceiverState (BitVec 256) (BitVec 256)) (b : ℕ)
    (hIdx : rs.lastIndex < 2 ^ b)
    (hSk : ∀ p ∈ rs.skippedKeys, p.1 < 2 ^ b) :
    (BitCodec.encode rs).length ≤
      256 + (2 * b + 2) + 1 + rs.skippedKeys.length * (2 * b + 259) := by
  rw [encode_fsRecvSt_length]
  have hL := encode_nat_length_le_of_lt_pow hIdx
  have hList := encode_list_length_le_uniform rs.skippedKeys (2 * b + 258) fun p hp => by
    rw [encode_prod_length, encode_bitVec_length]
    have hk := encode_nat_length_le_of_lt_pow (hSk p hp)
    omega
  rw [show 2 * b + 258 + 1 = 2 * b + 259 by omega] at hList
  omega

/-- Encoding length of `CKA.DDH.State (BitVec 256) Pt`. -/
theorem encode_ddhState_length_le {Pt : Type} [BitCodec Pt] (ptMax : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ ptMax)
    (γ : CryptoGames.CKA.DDH.State (BitVec 256) Pt) :
    (BitCodec.encode γ).length ≤ 1 + max ptMax 256 := by
  cases γ with
  | pub h =>
      change (false :: BitCodec.encode h).length ≤ _
      simp only [List.length_cons]
      have := hPt h
      omega
  | exp x =>
      change (true :: BitCodec.encode x).length ≤ _
      simp only [List.length_cons, encode_bitVec_length]
      omega

/-- Exact decomposition of `(BitCodec.encode (some s)).length` for a `Fig8St Pt` (`PartyState`). -/
theorem encode_opt_partyState_length_eq {Pt : Type} [BitCodec Pt] (s : Fig8St Pt) :
    (BitCodec.encode (some s)).length =
      1 + 1 + 256 + (BitCodec.encode s.vS).length +
        (BitCodec.encode ((List.range (s.tcur + 1)).map s.vR)).length +
        (BitCodec.encode s.γ).length + (BitCodec.encode s.curCkaMsg).length +
        (BitCodec.encode s.tcur).length := by
  have hparty : (BitCodec.encode s.id).length = 1 := by cases s.id <;> rfl
  rw [encode_option_some_length]
  change (BitCodec.encode (s.id, s.root, s.vS, (List.range (s.tcur + 1)).map s.vR, s.γ,
    s.curCkaMsg, s.tcur)).length + 1 = _
  simp only [encode_prod_length, hparty, encode_bitVec_length]
  omega

/-- Same for an alternate `vS` coming from `fsCertAns .cs` (`(encode (some ss)).length ≤ 2 ^ 12`),
without opening `ss.lastIndex`. -/
theorem encode_opt_partyState_le_fig8CrCap_of_vSLen {Pt : Type} [BitCodec Pt] (s : Fig8St Pt)
    (q : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hvSLen : (BitCodec.encode s.vS).length ≤ 2 ^ 12)
    (htcurLt : s.tcur < 2 ^ 192) (htcurLe : s.tcur ≤ q + 10)
    (hvR_idx : ∀ k < s.tcur + 1, ∀ rs, s.vR k = some rs → rs.lastIndex < 2 ^ 192)
    (hvR_sk : ∀ k < s.tcur + 1, ∀ rs, s.vR k = some rs → ∀ p ∈ rs.skippedKeys, p.1 < 2 ^ 192)
    (hSkSum : ((List.range (s.tcur + 1)).map fun k =>
        match s.vR k with | none => 0 | some rs => rs.skippedKeys.length).sum ≤
      (q + 2) * maxForwardJumps) :
    (BitCodec.encode (some s)).length ≤ 2 ^ 28 * (q + 2) := by
  rw [encode_opt_partyState_length_eq]
  have hγLen := encode_ddhState_length_le 768 hPt s.γ
  have hcurLen : (BitCodec.encode s.curCkaMsg).length ≤ 768 + 1 :=
    encode_option_length_le s.curCkaMsg fun p _ => hPt p
  have htLen := encode_nat_length_le_of_lt_pow htcurLt
  have hvrLen :
      (BitCodec.encode ((List.range (s.tcur + 1)).map s.vR)).length ≤
        1 + (s.tcur + 1) * (261 + 2 * 192) +
          (((List.range (s.tcur + 1)).map fun k =>
              match s.vR k with | none => 0 | some rs => rs.skippedKeys.length).sum) *
            (2 * 192 + 259) := by
    rw [encode_list_length_le_sum, List.length_map, List.length_range]
    have hmap :
        ∀ (ks : List ℕ), (∀ k ∈ ks, k < s.tcur + 1) →
          ((ks.map s.vR).map fun x => (BitCodec.encode x).length).sum ≤
            ks.length * (260 + 2 * 192) +
              ((ks.map fun k =>
                match s.vR k with | none => 0 | some rs => rs.skippedKeys.length).sum) *
                (2 * 192 + 259) := by
      intro ks hks
      induction ks with
      | nil => simp
      | cons k ks ih =>
          have hmem : k < s.tcur + 1 := hks k (by simp)
          have hrest := ih (fun j hj => hks j (by simp [hj]))
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          cases hk : s.vR k with
          | none =>
              have h1 : (BitCodec.encode (none :
                  Option (RatchetReceiverState (BitVec 256) (BitVec 256)))).length = 1 := rfl
              rw [h1]
              nlinarith
          | some rs =>
              have h1 : (BitCodec.encode (some rs)).length = (BitCodec.encode rs).length + 1 :=
                encode_option_some_length rs
              have hrs := encode_fsRecvSt_length_le rs 192 (hvR_idx k hmem rs hk)
                (hvR_sk k hmem rs hk)
              nlinarith
    have hm := hmap (List.range (s.tcur + 1)) (fun k hk => List.mem_range.mp hk)
    rw [List.length_range] at hm
    nlinarith
  have hmJ : maxForwardJumps = 25000 := rfl
  rw [hmJ] at hSkSum
  have hterm1 : (s.tcur + 1) * (261 + 2 * 192) ≤ (q + 11) * 645 := by nlinarith
  have hterm2 :
      ((List.range (s.tcur + 1)).map fun k =>
          match s.vR k with | none => 0 | some rs => rs.skippedKeys.length).sum *
        (2 * 192 + 259) ≤ ((q + 2) * 25000) * 643 :=
    Nat.mul_le_mul_right 643 hSkSum
  have hpow : (2 : ℕ) ^ 28 = 268435456 := by norm_num
  have hmax : max 768 256 = 768 := rfl
  rw [hmax] at hγLen
  omega

end BitCodecLengths

/-! ## §3. `fsCertAns` (`fsChalAnsA_at`) and `sharedWF_fs` projections -/

section FromFsAns

variable {ℓ w n q capPrim capNat : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- Generic projection from `fsChalAnsA_at` on a challenger tag `g₀`: bit-length ≤ `capTag g₀`,
`ValFitsW w`, and `NatLeavesLt (capNat + 1)`. -/
theorem fsChalAnsA_at_proj {capTag : FSAEADTag → ℕ} (g₀ : FSAEADTag)
    {x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote}
    {y : ((fsaeadHeaderIface ℓ Pt).cod g₀).denote}
    (h : fsChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w capPrim capTag capNat (.inr (.inr g₀)) x y) :
    ((MainSecurity.OracleRangeCodec.codec (G := FsG Pt ℓ) (fsHdrToQ ℓ Pt g₀ x)).encode
        (fsHdrAnsFwd ℓ Pt g₀ x y)).length ≤ capTag g₀ ∧
      ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod g₀) y ∧
      NatLeavesLt (capNat + 1) ((fsaeadHeaderIface ℓ Pt).cod g₀) y :=
  ⟨h.1, h.2.1, h.2.2⟩

end FromFsAns

/-! ## §4. `Fig8RMatch` & `fig8AdaptR` transfer across all 5 `Fig8G` arms -/

section AdaptRTransfer

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]

/-- Postcondition predicate on a source-codec `fig8SrcRT` value matched against query `t` with
parametric arm bit-length bounds `(cap0, cap1, cap2)`. -/
@[expose] def SrcROutOK (cap0 cap1 cap2 : ℕ) (t : (Fig8G Pt ℓ).Domain)
    (r₂ : (fig8SrcRT ℓ Pt).denote) : Prop :=
  match t, r₂ with
  | .inl (.inl (.inl (.inl _))), .inl (.inl (.inl (.inl ct?))) =>
      ∀ ct, ct? = some ct →
        (BitCodec.encode (some (fig8CtOfV (ℓ := ℓ) (Pt := Pt) ct))).length ≤ cap0
  | .inl (.inl (.inl (.inr _))), .inl (.inl (.inl (.inr ct?))) =>
      ∀ ct, ct? = some ct →
        (BitCodec.encode (some (fig8CtOfV (ℓ := ℓ) (Pt := Pt) ct))).length ≤ cap0
  | .inl (.inl (.inr _)), .inl (.inl (.inr rr?)) =>
      ∀ rr, rr? = some rr →
        (BitCodec.encode (some (smRrDec (fun (pv, m) => (lpubOfV pv, m)) rr))).length ≤ cap1
  | .inl (.inr _), .inl (.inr rr?) =>
      ∀ rr, rr? = some rr →
        (BitCodec.encode (some (smRrDec (fun (pv, m) => (lpubOfV pv, m)) rr))).length ≤ cap1
  | .inr _, .inr st? =>
      ∀ st, st? = some st →
        (BitCodec.encode (some (fig8StOfV (ℓ := ℓ) (Pt := Pt) st))).length ≤ cap2 ∧
        ∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none
  | _, _ => 1 ≤ cap0 ∧ 1 ≤ cap1 ∧ 1 ≤ cap2

/-- Any mismatch in `fig8AdaptR` returns `none` on the query's arm; matching arms forward the
value verbatim. Hence `SrcROutOK cap0 cap1 cap2 w t r₂` transfers through `fig8AdaptR` to
`Fig8RMatch t out ∧ Fig8ROutBoundAt cap0 cap1 cap2 w out`. -/
theorem fig8AdaptR_post
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    {cap0 cap1 cap2 w : ℕ} (h0 : 1 ≤ cap0) (h1 : 1 ≤ cap1) (h2 : 1 ≤ cap2)
    (t : (Fig8G Pt ℓ).Domain) (r₂ : (fig8SrcRT ℓ Pt).denote)
    (h : SrcROutOK (ℓ := ℓ) (Pt := Pt) cap0 cap1 cap2 t r₂) :
    let out := (fig8AdaptR ℓ Pt C Dh encPt encT lam).eval
      (.cons r₂ (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))
    Fig8RMatch t out ∧ Fig8ROutBoundAt (ℓ := ℓ) (Pt := Pt) cap0 cap1 cap2 w out := by
  have hNone0 : Fig8ROutBoundAt (ℓ := ℓ) (Pt := Pt) cap0 cap1 cap2 w (.inl none) := by
    apply fig8ROutBoundAt_arm0_of_len; exact h0
  have hNone1 : Fig8ROutBoundAt (ℓ := ℓ) (Pt := Pt) cap0 cap1 cap2 w (.inr (.inl none)) := by
    apply fig8ROutBoundAt_arm1_of_len; exact h1
  have hNone2 : Fig8ROutBoundAt (ℓ := ℓ) (Pt := Pt) cap0 cap1 cap2 w (.inr (.inr none)) := by
    apply fig8ROutBoundAt_arm2_of_len; exact h2
  rcases t with (((⟨p, ⟨pub, m⟩, r⟩ | ⟨p, ⟨pub0, m0⟩, ⟨pub1, m1⟩, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p <;>
    rcases r₂ with (((ct? | ct?) | rr?) | rr?) | st?
  · cases ct? with
    | none => exact ⟨fig8RMatch_inl_none _, hNone0⟩
    | some ct =>
        refine ⟨Or.inr (Or.inr (Or.inr trivial)), fig8ROutBoundAt_arm0_of_len _ ?_⟩
        exact h ct rfl
  · exact ⟨fig8RMatch_inl_none _, hNone0⟩
  · exact ⟨fig8RMatch_inl_none _, hNone0⟩
  · exact ⟨fig8RMatch_inl_none _, hNone0⟩
  · exact ⟨fig8RMatch_inl_none _, hNone0⟩
  · exact ⟨fig8RMatch_inl_none _, hNone0⟩
  · cases ct? with
    | none => exact ⟨fig8RMatch_inl_none _, hNone0⟩
    | some ct =>
        refine ⟨Or.inr (Or.inr (Or.inr trivial)), fig8ROutBoundAt_arm0_of_len _ ?_⟩
        exact h ct rfl
  · exact ⟨fig8RMatch_inl_none _, hNone0⟩
  · exact ⟨fig8RMatch_inl_none _, hNone0⟩
  · exact ⟨fig8RMatch_inl_none _, hNone0⟩
  · exact ⟨fig8RMatch_inr_inl_none _, hNone1⟩
  · exact ⟨fig8RMatch_inr_inl_none _, hNone1⟩
  · cases rr? with
    | none => exact ⟨fig8RMatch_inr_inl_none _, hNone1⟩
    | some rr =>
        refine ⟨Or.inr (Or.inr (Or.inr trivial)), fig8ROutBoundAt_arm1_of_len _ ?_⟩
        exact h rr rfl
  · exact ⟨fig8RMatch_inr_inl_none _, hNone1⟩
  · exact ⟨fig8RMatch_inr_inl_none _, hNone1⟩
  · exact ⟨fig8RMatch_inr_inl_none _, hNone1⟩
  · exact ⟨fig8RMatch_inr_inl_none _, hNone1⟩
  · exact ⟨fig8RMatch_inr_inl_none _, hNone1⟩
  · cases rr? with
    | none => exact ⟨fig8RMatch_inr_inl_none _, hNone1⟩
    | some rr =>
        refine ⟨Or.inr (Or.inr (Or.inr trivial)), fig8ROutBoundAt_arm1_of_len _ ?_⟩
        exact h rr rfl
  · exact ⟨fig8RMatch_inr_inl_none _, hNone1⟩
  · exact ⟨fig8RMatch_inr_inr_none _, hNone2⟩
  · exact ⟨fig8RMatch_inr_inr_none _, hNone2⟩
  · exact ⟨fig8RMatch_inr_inr_none _, hNone2⟩
  · exact ⟨fig8RMatch_inr_inr_none _, hNone2⟩
  · cases st? with
    | none => exact ⟨fig8RMatch_inr_inr_none _, hNone2⟩
    | some st =>
        obtain ⟨hLen, hTail⟩ := h st rfl
        rcases st with ⟨bp, rk, vs?, vrTbl, γv, cur?, tc⟩
        exact ⟨Or.inr (Or.inr (Or.inr hTail)), fig8ROutBoundAt_arm2_of_len _ hLen⟩

/-- Specialization of `fig8AdaptR_post` to the widened `Fig8ROutBound26` caps
(`48 * ℓ + 2 ^ 26`, `2 * n + 48 * ℓ + 2 ^ 26`, `48 * ℓ + 2 ^ 28 * (q + 2)`). -/
theorem fig8AdaptR_post26
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    (w n q : ℕ) (t : (Fig8G Pt ℓ).Domain) (r₂ : (fig8SrcRT ℓ Pt).denote)
    (h : SrcROutOK (ℓ := ℓ) (Pt := Pt)
      (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2)) t r₂) :
    let out := (fig8AdaptR ℓ Pt C Dh encPt encT lam).eval
      (.cons r₂ (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))
    Fig8RMatch t out ∧ Fig8ROutBound26 (ℓ := ℓ) (Pt := Pt) w n q out :=
  fig8AdaptR_post (by omega) (by omega)
    (le_trans (Nat.one_le_two_pow)
      (le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (Nat.le_add_left _ _)))
    t r₂ h

end AdaptRTransfer

/-! ## §5. Tail helper for `foldr` table unlifting (`corrupt` `.vR` tail = `none`) -/

section TailHelper

end TailHelper

end Computational.Proofs.WordRAM.Session.RedFSAuthPosts
