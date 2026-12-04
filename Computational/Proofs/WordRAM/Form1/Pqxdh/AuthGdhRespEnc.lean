/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqPhaseLaySer  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# Encoded `authRdec` length from a `ValLev` response shape (`AuthGdhRespEnc`)

Untrusted, proof-side only.

`auGdhRespShpK k30 kMax` is an `O(1)` `TyLev` shape on `authRespAtomicTy` (header / key byte
leaves `≤ k30`, `spqrMsg` / `aeadCt` / `pt` leaves `≤ kMax`, `drKey` / root-KDF leaves `≤ 32`).
`authRdec_encode_le_of_valLev` bounds the `BitCodec` encoding of `authRdec r` constructor-wise by
`54 * k30 + 18 * kMax + 1500` on every `NoDhSecretsAuth` response `r` satisfying that shape (at any
`L4`).
-/

public section

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhRespEnc

open _root_.SignalPqxdh.Costed (authRT authRdec)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (BLen TyLev ValLev tyLevConst)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth)

/-- `O(1)` response shape on `authRespAtomicTy`, parametric in the header/key byte bound `k30`
and the `spqrMsg` / `aeadCt` / `pt` byte bound `kMax`; `drKey` / `rk` / root-KDF fields at `32`. -/
@[expose] def auGdhRespShpK (k30 kMax : ℕ) :
    TyLev Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRespAtomicTy :=
  let c0 := BLen.const 0
  let c32 := BLen.const 32
  let c30k := BLen.const k30
  let cMax := BLen.const kMax
  let pkmShp : TyLev _root_.SignalPqxdh.Costed.preKeyMsgT :=
    (tyLevConst c30k _, (c30k, (cMax, cMax)))
  ((),
  ((c30k, c30k),
  (c30k,
  ((c30k, c30k),
  (tyLevConst c30k _,
  (pkmShp,
  ((tyLevConst c32 _, (c32, (c30k, pkmShp))),
  ((),
  ((tyLevConst c32 _, (c30k, (c30k, cMax))),
  (tyLevConst c32 _,
  ((c32, c32),
   tyLevConst c0 _)))))))))))

open _root_.MainSecurity (BitCodec)
in
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len)
in
private theorem eB {L4 k : ℕ} (x : SignalPqxdh.Bytes)
    (h : x.length ≤ BLen.eval 0 0 0 L4 (BLen.const k)) :
    (BitCodec.encode x).length ≤ 9 * k + 1 := by
  rw [encode_bytes_len]
  simp only [BLen.eval, BLen.const] at h
  omega

open _root_.MainSecurity (BitCodec)
in
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_nat_len_le)
in
private theorem eN (k : ℕ) (hk : k ≤ 11) : (BitCodec.encode k).length ≤ 12 := by
  have h1 := encode_nat_len_le k
  have h2 : Nat.log 2 (k + 1) < 4 :=
    Nat.log_lt_of_lt_pow (by positivity) (by omega : k + 1 < 2 ^ 4)
  omega

open _root_.MainSecurity (BitCodec)
in
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_uint32_pqxdh_len)
in
private theorem eU (u : UInt32) : (BitCodec.encode u).length ≤ 32 := by
  rw [encode_uint32_pqxdh_len]

open _root_.MainSecurity (BitCodec)
in
private theorem eOU (o : Option UInt32) : (BitCodec.encode o).length ≤ 33 := by
  rcases o with _ | u
  · simp [BitCodec.encode]
  · change (true :: BitCodec.encode u).length ≤ 33
    have := eU u
    simp only [List.length_cons]; omega

open _root_.MainSecurity (BitCodec)
in
/-- **Constructor-wise encoded length of `authRdec r` under `auGdhRespShpK k30 kMax`.** -/
theorem authRdec_encode_le_of_valLev {k30 kMax L4 : ℕ} (r : authRT.denote)
    (hno : NoDhSecretsAuth r)
    (hv : ValLev 0 0 0 L4
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRespAtomicTy
      (auGdhRespShpK k30 kMax) r) :
    (BitCodec.encode (authRdec r)).length ≤ 54 * k30 + 18 * kMax + 1500 := by
  rcases r with u0 | ⟨a, b⟩ | pk | ⟨a, b⟩ | bnd | msg | ⟨dk, rk, ck, msg⟩ | u7 |
      ⟨dk, rk, ck, pt⟩ | dk | ⟨rk, ck⟩ | dh
  · cases u0
    change (BitCodec.encode (0 : Nat)).length ≤ _
    have := eN 0 (by decide); omega
  · obtain ⟨ha, hb⟩ := hv
    have e1 := eB (L4 := L4) (k := k30) a ha
    have e2 := eB (L4 := L4) (k := k30) b hb
    change (BitCodec.encode (1 : Nat) ++ BitCodec.encode (a : SignalPqxdh.Bytes) ++
      BitCodec.encode (b : SignalPqxdh.Bytes)).length ≤ _
    have ht := eN 1 (by decide)
    simp only [List.length_append]; omega
  · have e1 := eB (L4 := L4) (k := k30) pk hv
    change (BitCodec.encode (2 : Nat) ++ BitCodec.encode (pk : SignalPqxdh.Bytes)).length ≤ _
    have ht := eN 2 (by decide)
    simp only [List.length_append]; omega
  · obtain ⟨ha, hb⟩ := hv
    have e1 := eB (L4 := L4) (k := k30) a ha
    have e2 := eB (L4 := L4) (k := k30) b hb
    change (BitCodec.encode (3 : Nat) ++ BitCodec.encode (a : SignalPqxdh.Bytes) ++
      BitCodec.encode (b : SignalPqxdh.Bytes)).length ≤ _
    have ht := eN 3 (by decide)
    simp only [List.length_append]; omega
  · obtain ⟨ik, spkId, spk, sig, opk, pqId, pqspk, pqsig⟩ := bnd
    obtain ⟨h1, -, h3, h4, h5, -, h7, h8⟩ := hv
    have e1 := eB (L4 := L4) (k := k30) ik h1
    have e3 := eB (L4 := L4) (k := k30) spk h3
    have e4 := eB (L4 := L4) (k := k30) sig h4
    have e7 := eB (L4 := L4) (k := k30) pqspk h7
    have e8 := eB (L4 := L4) (k := k30) pqsig h8
    have u2 := eU spkId
    have u6 := eU pqId
    have hopkB : (BitCodec.encode (opk : Option (UInt32 × SignalPqxdh.Bytes))).length ≤
        33 + 9 * k30 + 1 := by
      rcases opk with _ | ⟨uid, o⟩
      · simp [BitCodec.encode]
      · have ho := eB (L4 := L4) (k := k30) o h5.2
        have hu := eU uid
        change (true :: (BitCodec.encode (uid : UInt32) ++
          BitCodec.encode (o : SignalPqxdh.Bytes))).length ≤ _
        simp only [List.length_cons, List.length_append]
        omega
    change (BitCodec.encode (4 : Nat) ++ (BitCodec.encode (ik : SignalPqxdh.Bytes) ++
      BitCodec.encode (spkId : UInt32) ++ BitCodec.encode (spk : SignalPqxdh.Bytes) ++
      BitCodec.encode (sig : SignalPqxdh.Bytes) ++
      BitCodec.encode (opk : Option (UInt32 × SignalPqxdh.Bytes)) ++
      BitCodec.encode (pqId : UInt32) ++ BitCodec.encode (pqspk : SignalPqxdh.Bytes) ++
      BitCodec.encode (pqsig : SignalPqxdh.Bytes))).length ≤ _
    have ht := eN 4 (by decide)
    simp only [List.length_append]
    omega
  · obtain ⟨⟨ikA, ekA, spkId, opkId, pqId, kem⟩, eph, pq, ae⟩ := msg
    obtain ⟨⟨h1, h2, -, -, -, h6⟩, h7, h8, h9⟩ := hv
    have e1 := eB (L4 := L4) (k := k30) ikA h1
    have e2 := eB (L4 := L4) (k := k30) ekA h2
    have e6 := eB (L4 := L4) (k := k30) kem h6
    have e7 := eB (L4 := L4) (k := k30) eph h7
    have e8 := eB (L4 := L4) (k := kMax) pq h8
    have e9 := eB (L4 := L4) (k := kMax) ae h9
    have u3 := eU spkId
    have u5 := eU pqId
    have ho := eOU opkId
    change (BitCodec.encode (5 : Nat) ++ ((BitCodec.encode (ikA : SignalPqxdh.Bytes) ++
      BitCodec.encode (ekA : SignalPqxdh.Bytes) ++ BitCodec.encode (spkId : UInt32) ++
      BitCodec.encode (opkId : Option UInt32) ++ BitCodec.encode (pqId : UInt32) ++
      BitCodec.encode (kem : SignalPqxdh.Bytes)) ++ BitCodec.encode (eph : SignalPqxdh.Bytes) ++
      BitCodec.encode (pq : SignalPqxdh.Bytes) ++
      BitCodec.encode (ae : SignalPqxdh.Bytes))).length ≤ _
    have ht := eN 5 (by decide)
    simp only [List.length_append]
    omega
  · obtain ⟨rk0, ck0, pq0⟩ := dk
    obtain ⟨⟨ikA, ekA, spkId, opkId, pqId, kem⟩, eph, pq, ae⟩ := msg
    obtain ⟨⟨hd1, hd2, hd3⟩, hrk, hck, ⟨h1, h2, -, -, -, h6⟩, h7, h8, h9⟩ := hv
    have d1 := eB (L4 := L4) (k := 32) rk0 hd1
    have d2 := eB (L4 := L4) (k := 32) ck0 hd2
    have d3 := eB (L4 := L4) (k := 32) pq0 hd3
    have dr := eB (L4 := L4) (k := 32) rk hrk
    have dc := eB (L4 := L4) (k := k30) ck hck
    have e1 := eB (L4 := L4) (k := k30) ikA h1
    have e2 := eB (L4 := L4) (k := k30) ekA h2
    have e6 := eB (L4 := L4) (k := k30) kem h6
    have e7 := eB (L4 := L4) (k := k30) eph h7
    have e8 := eB (L4 := L4) (k := kMax) pq h8
    have e9 := eB (L4 := L4) (k := kMax) ae h9
    have u3 := eU spkId
    have u5 := eU pqId
    have ho := eOU opkId
    change (BitCodec.encode (6 : Nat) ++ (BitCodec.encode (rk0 : SignalPqxdh.Bytes) ++
      BitCodec.encode (ck0 : SignalPqxdh.Bytes) ++ BitCodec.encode (pq0 : SignalPqxdh.Bytes)) ++
      BitCodec.encode (rk : SignalPqxdh.Bytes) ++ BitCodec.encode (ck : SignalPqxdh.Bytes) ++
      ((BitCodec.encode (ikA : SignalPqxdh.Bytes) ++
      BitCodec.encode (ekA : SignalPqxdh.Bytes) ++ BitCodec.encode (spkId : UInt32) ++
      BitCodec.encode (opkId : Option UInt32) ++ BitCodec.encode (pqId : UInt32) ++
      BitCodec.encode (kem : SignalPqxdh.Bytes)) ++ BitCodec.encode (eph : SignalPqxdh.Bytes) ++
      BitCodec.encode (pq : SignalPqxdh.Bytes) ++
      BitCodec.encode (ae : SignalPqxdh.Bytes))).length ≤ _
    have ht := eN 6 (by decide)
    simp only [List.length_append]
    omega
  · cases u7
    change (BitCodec.encode (7 : Nat)).length ≤ _
    have := eN 7 (by decide); omega
  · obtain ⟨rk0, ck0, pq0⟩ := dk
    obtain ⟨⟨hd1, hd2, hd3⟩, hrk, hck, hpt⟩ := hv
    have d1 := eB (L4 := L4) (k := 32) rk0 hd1
    have d2 := eB (L4 := L4) (k := 32) ck0 hd2
    have d3 := eB (L4 := L4) (k := 32) pq0 hd3
    have dr := eB (L4 := L4) (k := k30) rk hrk
    have dc := eB (L4 := L4) (k := k30) ck hck
    have dp := eB (L4 := L4) (k := kMax) pt hpt
    change (BitCodec.encode (8 : Nat) ++ (BitCodec.encode (rk0 : SignalPqxdh.Bytes) ++
      BitCodec.encode (ck0 : SignalPqxdh.Bytes) ++ BitCodec.encode (pq0 : SignalPqxdh.Bytes)) ++
      BitCodec.encode (rk : SignalPqxdh.Bytes) ++ BitCodec.encode (ck : SignalPqxdh.Bytes) ++
      BitCodec.encode (pt : SignalPqxdh.Bytes)).length ≤ _
    have ht := eN 8 (by decide)
    simp only [List.length_append]
    omega
  · obtain ⟨rk0, ck0, pq0⟩ := dk
    obtain ⟨hd1, hd2, hd3⟩ := hv
    have d1 := eB (L4 := L4) (k := 32) rk0 hd1
    have d2 := eB (L4 := L4) (k := 32) ck0 hd2
    have d3 := eB (L4 := L4) (k := 32) pq0 hd3
    change (BitCodec.encode (9 : Nat) ++ (BitCodec.encode (rk0 : SignalPqxdh.Bytes) ++
      BitCodec.encode (ck0 : SignalPqxdh.Bytes) ++
      BitCodec.encode (pq0 : SignalPqxdh.Bytes))).length ≤ _
    have ht := eN 9 (by decide)
    simp only [List.length_append]
    omega
  · obtain ⟨hrk, hck⟩ := hv
    have dr := eB (L4 := L4) (k := 32) rk hrk
    have dc := eB (L4 := L4) (k := 32) ck hck
    change (BitCodec.encode (10 : Nat) ++ BitCodec.encode (rk : SignalPqxdh.Bytes) ++
      BitCodec.encode (ck : SignalPqxdh.Bytes)).length ≤ _
    have ht := eN 10 (by decide)
    simp only [List.length_append]
    omega
  · exact hno.elim

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhRespEnc
