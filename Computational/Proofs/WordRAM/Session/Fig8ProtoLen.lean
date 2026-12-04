/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSignalMessage  -- proof-setup: allow-public-import SignalMessage, protoSignalCodec, ProtoSignalMessage, and decode appear in exported signatures
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.AtomicOps  -- proof-setup: allow-public-import atomicPureOps appears in exported signature
import Computational.Proofs.WordRAM.Session.OuterDFPrngOps
import Mathlib.Tactic.Linarith

/-!
# Additive byte-length conservation for `protoSignalCodec.decode` (`Session/Fig8ProtoLen`, C7C)

**Not trusted.** Delegates the protobuf byte-length conservation lemmas to `OuterDFPrngOps` and
exports the `fsRecv` `n`-slope arithmetic checks.
-/

public section

set_option autoImplicit false

open CryptoGames.LibsignalSession (ProtoSignalMessage SignalMessage)
open CryptoVerification.LibsignalProtoCodec (WireType decode mergeField mergeBytes protoSignalCodec)
open ReductionDsl (atomicPureOps)

namespace Computational.Proofs.WordRAM.Session.Fig8ProtoLen

/-- Optional byte-list length (`0` for `none`). -/
@[expose] def optBytesLen : Option (List (BitVec 8)) → ℕ
  | none => 0
  | some v => v.length

/-- Sum of the three variable-length payload fields of `ProtoSignalMessage` (`4`, `5`, `6`). -/
@[expose] def protoPayloadSum (p : ProtoSignalMessage) : ℕ :=
  optBytesLen p.ciphertext + optBytesLen p.pqRatchet + optBytesLen p.addresses

private theorem optBytesLen_eq :
    ∀ o : Option (List (BitVec 8)),
      optBytesLen o = Computational.Proofs.WordRAM.Session.OuterDFPrngOps.optBytesLen o
  | none => rfl
  | some _ => rfl

private theorem protoPayloadSum_eq (p : ProtoSignalMessage) :
    protoPayloadSum p = Computational.Proofs.WordRAM.Session.OuterDFPrngOps.protoPayloadSum p := by
  simp only [protoPayloadSum, Computational.Proofs.WordRAM.Session.OuterDFPrngOps.protoPayloadSum,
    optBytesLen_eq]

/-- `mergeBytes` slices `(r0.take len, r0.drop len)` from `r0`, so `v.length + rest.length ≤ bs.length`. -/
theorem mergeBytes_sum_le (wt : WireType) (bs : List (BitVec 8))
    {v rest : List (BitVec 8)} (h : mergeBytes wt bs = some (v, rest)) :
    v.length + rest.length ≤ bs.length :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngOps.mergeBytes_sum_le wt bs h

/-- Each `mergeField` step conserves `protoPayloadSum p + bs.length`. -/
theorem mergeField_sum_le {p p' : ProtoSignalMessage}
    {tag : ℕ} {wt : WireType} {bs rest : List (BitVec 8)}
    (h : mergeField p tag wt bs = some (p', rest)) :
    protoPayloadSum p' + rest.length ≤ protoPayloadSum p + bs.length := by
  simpa only [protoPayloadSum_eq] using
    Computational.Proofs.WordRAM.Session.OuterDFPrngOps.mergeField_sum_le h

/-- **Additive conservation for `protoSignalCodec.decode`**: the sum of the decoded
`ciphertext`, `pqRatchet`, and `addresses` byte lengths never exceeds `bs.length`. -/
theorem protoSignal_decode_sum_le (bs : List (BitVec 8)) {p : ProtoSignalMessage}
    (h : decode bs = some p) :
    protoPayloadSum p ≤ bs.length := by
  simpa only [protoPayloadSum_eq] using
    Computational.Proofs.WordRAM.Session.OuterDFPrngOps.protoSignal_decode_sum_le bs h

/-- **Additive conservation for `SignalMessage.tryFrom protoSignalCodec`**:
`m.ciphertext.length + m.pqRatchet.length + optBytesLen m.addresses ≤ body.length`. -/
theorem signalMessage_tryFrom_sum_le (body : List (BitVec 8)) {m : SignalMessage}
    (h : SignalMessage.tryFrom protoSignalCodec body = .ok m) :
    m.ciphertext.length + m.pqRatchet.length + optBytesLen m.addresses ≤ body.length := by
  simpa only [optBytesLen_eq] using
    Computational.Proofs.WordRAM.Session.OuterDFPrngOps.signalMessage_tryFrom_sum_le body h

/-- **Additive conservation for `atomicPureOps.eval .signalMsgParse`**: when parsing `body`
succeeds with `some (_, ct, pq, addr?)`, the sum of payload byte lengths satisfies
`ct.length + pq.length + optBytesLen addr? ≤ body.length`. -/
theorem signalMsgParse_eval_sum_le (ℓ : ℕ) (Pt : Type) (body : List (BitVec 8))
    {hdr : (ReductionDsl.signalHdrT (ℓ := ℓ) (Pt := Pt)).denote}
    {ct pq : List (BitVec 8)} {addr? : Option (List (BitVec 8))}
    (h : (atomicPureOps ℓ Pt).eval .signalMsgParse body = some (hdr, ct, pq, addr?)) :
    ct.length + pq.length + optBytesLen addr? ≤ body.length := by
  simpa only [optBytesLen_eq] using
    Computational.Proofs.WordRAM.Session.OuterDFPrngOps.signalMsgParse_eval_sum_le ℓ Pt body h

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
