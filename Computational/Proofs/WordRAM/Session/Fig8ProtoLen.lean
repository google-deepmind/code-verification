/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSignalMessage  -- proof-setup: allow-public-import SignalMessage, protoSignalCodec, ProtoSignalMessage, and decode appear in exported signatures
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.AtomicOps  -- proof-setup: allow-public-import atomicPureOps appears in exported signature
import Mathlib.Tactic.Linarith

/-!
# Additive byte-length conservation for `protoSignalCodec.decode` (`Session/Fig8ProtoLen`, C7C)

**Not trusted.** Self-contained proofs of protobuf byte-length conservation for
`protoSignalCodec.decode` / `SignalMessage.tryFrom` / `atomicPureOps.eval .signalMsgParse`
(zero `Session/` dependencies) and the `fsRecv` `n`-slope arithmetic check.
-/

public section

set_option autoImplicit false

open CryptoGames.LibsignalSession (ProtoSignalMessage SignalMessage)
open CryptoVerification.LibsignalProtoCodec (WireType decode decodeKey decodeLoop decodeVarint
  decodeVarintAux emptyProtoSignalMessage mergeBytes mergeField mergeUint32 protoSignalCodec
  skipBytes skipField skipGroup skipScalar)
open ReductionDsl (atomicPureOps)

namespace Computational.Proofs.WordRAM.Session.Fig8ProtoLen

/-- Optional byte-list length (`0` for `none`). -/
@[expose] def optBytesLen : Option (List (BitVec 8)) → ℕ
  | none => 0
  | some v => v.length

/-- Sum of the three variable-length payload fields of `ProtoSignalMessage` (`4`, `5`, `6`). -/
@[expose] def protoPayloadSum (p : ProtoSignalMessage) : ℕ :=
  optBytesLen p.ciphertext + optBytesLen p.pqRatchet + optBytesLen p.addresses

private theorem decodeVarintAux_len_le (i : ℕ) (acc : BitVec 64) (bs : List (BitVec 8))
    {v : BitVec 64} {rest : List (BitVec 8)} (h : decodeVarintAux i acc bs = some (v, rest)) :
    rest.length ≤ bs.length := by
  induction bs generalizing i acc with
  | nil => simp [decodeVarintAux] at h
  | cons b tail ih =>
    simp only [decodeVarintAux] at h
    split at h <;> split at h
    · cases h
    · injection h with hp; injection hp with _ hr; subst hr; exact Nat.le_succ _
    · cases h
    · exact Nat.le_trans (ih _ _ h) (Nat.le_succ _)

private theorem decodeVarint_len_le (bs : List (BitVec 8)) {v : BitVec 64} {rest : List (BitVec 8)}
    (h : decodeVarint bs = some (v, rest)) : rest.length ≤ bs.length :=
  decodeVarintAux_len_le 0 0 bs h

private theorem decodeKey_len_le (bs : List (BitVec 8)) {kw : ℕ × WireType} {rest : List (BitVec 8)}
    (h : decodeKey bs = some (kw, rest)) : rest.length ≤ bs.length := by
  unfold decodeKey at h
  cases hd : decodeVarint bs with
  | none => rw [hd] at h; cases h
  | some kr =>
    rcases kr with ⟨key, r0⟩
    have hr0 := decodeVarint_len_le bs hd
    rw [hd] at h; dsimp only at h
    split at h
    · cases h
    · cases hw : WireType.ofNat? (key.toNat % 8) with
      | none => rw [hw] at h; cases h
      | some wt =>
        rw [hw] at h; dsimp only at h
        split at h
        · cases h
        · injection h with hp; injection hp with _ hr; subst hr; exact hr0

private theorem skipBytes_len_le (n : ℕ) (bs : List (BitVec 8)) {rest : List (BitVec 8)}
    (h : skipBytes n bs = some rest) : rest.length ≤ bs.length := by
  unfold skipBytes at h
  split at h
  · cases h
  · injection h with hr; subst hr; simp

private theorem skipScalar_len_le (wt : WireType) (bs : List (BitVec 8))
    {rest : List (BitVec 8)} (h : skipScalar wt bs = some rest) : rest.length ≤ bs.length := by
  unfold skipScalar at h
  cases wt with
  | varint =>
    rcases Option.mem_map.mp h with ⟨⟨_, _⟩, hd, rfl⟩
    exact decodeVarint_len_le bs hd
  | thirtyTwoBit => exact skipBytes_len_le 4 bs h
  | sixtyFourBit => exact skipBytes_len_le 8 bs h
  | lengthDelimited =>
    cases hd : decodeVarint bs with
    | none => rw [hd] at h; cases h
    | some lr =>
      rcases lr with ⟨len, r0⟩
      rw [hd] at h; dsimp only at h
      exact Nat.le_trans (skipBytes_len_le len.toNat r0 h) (decodeVarint_len_le bs hd)
  | startGroup | endGroup => cases h

private theorem skipField_group_len_le : ∀ fuel : ℕ,
      (∀ depth tag wt bs rest, skipField fuel depth tag wt bs = some rest → rest.length ≤ bs.length) ∧
      (∀ depth tag bs rest, skipGroup fuel depth tag bs = some rest → rest.length ≤ bs.length)
  | 0 => ⟨fun _ _ _ _ _ h => by simp [skipField] at h, fun _ _ _ _ h => by simp [skipGroup] at h⟩
  | fuel + 1 => by
    obtain ⟨ihF, ihG⟩ := skipField_group_len_le fuel
    refine ⟨?_, ?_⟩
    · intro depth tag wt bs rest h
      unfold skipField at h
      split at h
      · cases h
      · cases wt with
        | endGroup => cases h
        | startGroup => exact ihG depth tag bs rest h
        | varint | sixtyFourBit | lengthDelimited | thirtyTwoBit => exact skipScalar_len_le _ bs h
    · intro depth tag bs rest h
      unfold skipGroup at h
      cases hk : decodeKey bs with
      | none => rw [hk] at h; cases h
      | some kw =>
        rcases kw with ⟨⟨itag, iwt⟩, r0⟩
        have hr0 := decodeKey_len_le bs hk
        rw [hk] at h
        cases iwt with
        | endGroup =>
          dsimp only at h
          split at h
          · injection h with hr; subst hr; exact hr0
          · cases h
        | varint | sixtyFourBit | lengthDelimited | startGroup | thirtyTwoBit =>
          dsimp only at h
          cases hf : skipField fuel (depth - 1) itag _ r0 with
          | none => rw [hf] at h; cases h
          | some r1 =>
            rw [hf] at h; dsimp only at h
            exact Nat.le_trans (ihG depth tag r1 rest h) (Nat.le_trans (ihF _ _ _ r0 r1 hf) hr0)

/-- `mergeBytes` slices `(r0.take len, r0.drop len)` from `r0`, so `v.length + rest.length ≤ bs.length`. -/
theorem mergeBytes_sum_le (wt : WireType) (bs : List (BitVec 8))
    {v rest : List (BitVec 8)} (h : mergeBytes wt bs = some (v, rest)) :
    v.length + rest.length ≤ bs.length := by
  unfold mergeBytes at h
  split at h
  · cases h
  · cases hd : decodeVarint bs with
    | none => rw [hd] at h; cases h
    | some lr =>
      rcases lr with ⟨len, r0⟩
      have hr0 := decodeVarint_len_le bs hd
      rw [hd] at h; dsimp only at h
      split at h
      · cases h
      · injection h with hp; injection hp with hv hr; subst hv hr
        simp only [List.length_take, List.length_drop]
        omega

private theorem mergeUint32_len_le (wt : WireType) (bs : List (BitVec 8))
    {v : BitVec 32} {rest : List (BitVec 8)} (h : mergeUint32 wt bs = some (v, rest)) :
    rest.length ≤ bs.length := by
  unfold mergeUint32 at h
  split at h
  · cases h
  · cases hd : decodeVarint bs with
    | none => rw [hd] at h; cases h
    | some vr =>
      rcases vr with ⟨_, r0⟩
      rw [hd] at h; dsimp only at h
      injection h with hp; injection hp with _ hr; subst hr
      exact decodeVarint_len_le bs hd

/-- Each `mergeField` step conserves `protoPayloadSum p + bs.length`. -/
theorem mergeField_sum_le {p p' : ProtoSignalMessage}
    {tag : ℕ} {wt : WireType} {bs rest : List (BitVec 8)}
    (h : mergeField p tag wt bs = some (p', rest)) :
    protoPayloadSum p' + rest.length ≤ protoPayloadSum p + bs.length := by
  unfold mergeField at h
  match tag with
  | 1 =>
    rcases Option.mem_map.mp h with ⟨⟨_, r⟩, hm, hp'⟩
    injection hp' with hp_eq hr_eq; subst hp_eq hr_eq
    have hle := mergeBytes_sum_le wt bs hm
    dsimp only [protoPayloadSum]; omega
  | 2 | 3 =>
    rcases Option.mem_map.mp h with ⟨⟨_, r⟩, hm, hp'⟩
    injection hp' with hp_eq hr_eq; subst hp_eq hr_eq
    have hle := mergeUint32_len_le wt bs hm
    dsimp only [protoPayloadSum]; omega
  | 4 | 5 | 6 =>
    rcases Option.mem_map.mp h with ⟨⟨v, r⟩, hm, hp'⟩
    injection hp' with hp_eq hr_eq; subst hp_eq hr_eq
    have hle := mergeBytes_sum_le wt bs hm
    dsimp only [protoPayloadSum, optBytesLen]; omega
  | 0 | _ + 7 =>
    rcases Option.mem_map.mp h with ⟨r, hs, hp'⟩
    injection hp' with hp_eq hr_eq; subst hp_eq hr_eq
    have hle := (skipField_group_len_le (2 * bs.length + 2)).1 _ _ _ bs r hs
    dsimp only [protoPayloadSum]; omega

private theorem decodeLoop_sum_le (fuel : ℕ) (p : ProtoSignalMessage) (bs : List (BitVec 8))
    {p' : ProtoSignalMessage} (h : decodeLoop fuel p bs = some p') :
    protoPayloadSum p' ≤ protoPayloadSum p + bs.length := by
  induction fuel generalizing p bs with
  | zero =>
    cases bs with
    | nil => simp only [decodeLoop, Option.some.injEq] at h; subst h; simp
    | cons _ _ => simp [decodeLoop] at h
  | succ fuel ih =>
    cases bs with
    | nil => simp only [decodeLoop, Option.some.injEq] at h; subst h; simp
    | cons b tail =>
      simp only [decodeLoop] at h
      cases hk : decodeKey (b :: tail) with
      | none => rw [hk] at h; cases h
      | some kw =>
        rcases kw with ⟨⟨tag, wt⟩, rest⟩
        have hrest := decodeKey_len_le (b :: tail) hk
        rw [hk] at h; dsimp only at h
        cases hm : mergeField p tag wt rest with
        | none => rw [hm] at h; cases h
        | some pr =>
          rcases pr with ⟨p1, rest'⟩
          rw [hm] at h; dsimp only at h
          have hmf := mergeField_sum_le hm
          have hih := ih p1 rest' h
          omega

/-- **Additive conservation for `protoSignalCodec.decode`**: the sum of the decoded
`ciphertext`, `pqRatchet`, and `addresses` byte lengths never exceeds `bs.length`. -/
theorem protoSignal_decode_sum_le (bs : List (BitVec 8)) {p : ProtoSignalMessage}
    (h : decode bs = some p) :
    protoPayloadSum p ≤ bs.length := by
  have h0 : protoPayloadSum emptyProtoSignalMessage = 0 := rfl
  have h1 := decodeLoop_sum_le bs.length emptyProtoSignalMessage bs h
  omega

/-- **Additive conservation for `SignalMessage.tryFrom protoSignalCodec`**:
`m.ciphertext.length + m.pqRatchet.length + optBytesLen m.addresses ≤ body.length`. -/
theorem signalMessage_tryFrom_sum_le (body : List (BitVec 8)) {m : SignalMessage}
    (h : SignalMessage.tryFrom protoSignalCodec body = .ok m) :
    m.ciphertext.length + m.pqRatchet.length + optBytesLen m.addresses ≤ body.length := by
  unfold SignalMessage.tryFrom at h
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases hd : protoSignalCodec.decode
          ((body.take (body.length - CryptoGames.LibsignalSession.macLength)).drop 1) with
        | none => rw [hd] at h; cases h
        | some p =>
          rw [hd] at h; dsimp only at h
          have hsum : protoPayloadSum p ≤ body.length := by
            have h1 := protoSignal_decode_sum_le _ hd
            simp only [List.length_drop, List.length_take] at h1
            omega
          cases hrk : p.ratchetKey with
          | none => rw [hrk] at h; cases h
          | some rk =>
            rw [hrk] at h; dsimp only at h
            cases hpk : CryptoGames.LibsignalSession.PublicKey.deserialize rk with
            | error _ => rw [hpk] at h; cases h
            | ok _ =>
              rw [hpk] at h; dsimp only at h
              cases hc : p.counter with
              | none => rw [hc] at h; cases h
              | some _ =>
                rw [hc] at h; dsimp only at h
                cases hct : p.ciphertext with
                | none => rw [hct] at h; cases h
                | some ct =>
                  rw [hct] at h; dsimp only at h
                  injection h with hm; subst hm
                  dsimp only [protoPayloadSum] at hsum
                  rw [hct] at hsum
                  cases hpq : p.pqRatchet with
                  | none =>
                    simp only [hpq, Option.getD_none, List.length_nil, optBytesLen] at hsum ⊢
                    omega
                  | some pq => simp only [hpq, Option.getD_some, optBytesLen] at hsum ⊢; omega

/-- **Additive conservation for `atomicPureOps.eval .signalMsgParse`**: when parsing `body`
succeeds with `some (_, ct, pq, addr?)`, the sum of payload byte lengths satisfies
`ct.length + pq.length + optBytesLen addr? ≤ body.length`. -/
theorem signalMsgParse_eval_sum_le (ℓ : ℕ) (Pt : Type) (body : List (BitVec 8))
    {hdr : (ReductionDsl.signalHdrT (ℓ := ℓ) (Pt := Pt)).denote}
    {ct pq : List (BitVec 8)} {addr? : Option (List (BitVec 8))}
    (h : (atomicPureOps ℓ Pt).eval .signalMsgParse body = some (hdr, ct, pq, addr?)) :
    ct.length + pq.length + optBytesLen addr? ≤ body.length := by
  dsimp only [atomicPureOps, ReductionDsl.AtomicPureOp.eval] at h
  cases hm : SignalMessage.tryFrom protoSignalCodec body with
  | error _ => rw [hm] at h; cases h
  | ok m =>
    rw [hm] at h; injection h with h1
    have hct : ct = m.ciphertext.take body.length := by simpa using congrArg (fun z => z.2.1) h1.symm
    have hpq : pq = m.pqRatchet.take body.length := by simpa using congrArg (fun z => z.2.2.1) h1.symm
    have haddr : addr? = m.addresses.map (·.take body.length) := by simpa using congrArg (fun z => z.2.2.2) h1.symm
    have hsum := signalMessage_tryFrom_sum_le body hm
    subst hct hpq haddr
    have h1' : (m.ciphertext.take body.length).length ≤ m.ciphertext.length := List.length_take_le' _ _
    have h2' : (m.pqRatchet.take body.length).length ≤ m.pqRatchet.length := List.length_take_le' _ _
    have h3' : optBytesLen (m.addresses.map (·.take body.length)) ≤ optBytesLen m.addresses := by
      cases m.addresses with
      | none => exact Nat.le_refl 0
      | some a => exact List.length_take_le' _ _
    omega

/-- **Exact `n`-slope arithmetic check for `fsRecvExpr` (`aeadDecExpr` + `lPubOfExpr`)**. -/
theorem fsRecv_n_slope_exact {w n wLen ct pq addr : ℕ} (hw : 64 ≤ w)
    (hwLen : 9 * wLen ≤ 2 * n) (hsum : ct + pq + addr ≤ wLen) :
    97 * (9 * (wLen + addr) + 9 * ct) +
      3 * (1377 * (2 * wLen / 32)) +
      2 * (1377 * ((wLen + ct + pq + addr) / 32)) +
      1377 * (pq / w) + 1377 * (addr / w) ≤ 489 * n := by
  have hpq : pq / w ≤ pq / 64 := Nat.div_le_div_left hw (by decide)
  have had : addr / w ≤ addr / 64 := Nat.div_le_div_left hw (by decide)
  have h1 : 97 * (9 * (wLen + addr) + 9 * ct) ≤ 388 * n := by omega
  have h2 : 2 * wLen / 32 ≤ wLen / 16 := by omega
  have h3 : (wLen + ct + pq + addr) / 32 ≤ (2 * wLen) / 32 := Nat.div_le_div_right (by omega)
  have h4 : 9 * 16 * (wLen / 16) ≤ 2 * n := by omega
  have h5 : 9 * 64 * (pq / 64 + addr / 64) ≤ 2 * n := by
    have : 64 * (pq / 64) + 64 * (addr / 64) ≤ pq + addr := by omega
    omega
  omega

end Computational.Proofs.WordRAM.Session.Fig8ProtoLen
