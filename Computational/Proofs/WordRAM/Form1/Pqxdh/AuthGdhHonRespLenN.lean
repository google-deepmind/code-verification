/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonCertsN -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonNoDh -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonTransfer -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqPhaseLaySer -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# Tight Honest Response Length on the Auth GDH `handle` Step (`AuthGdhHonRespLenN`)

Untrusted proof module (`std3` axioms only).

* `authRdec_encode_le_N`: under `ValLev L1 L2 L3 L4 … auGdhHonRespShpN r` and
  `NoDhSecretsAuth r`, the encoded `authRdec r` is at most
  `max (auHonC5 + 9 * L1) (max (auHonC8 + 9 * L2) auHonCo)`, independently of `L4`.
  Here `auHonC5 = 224000` (send constructors `5` / `6`), `auHonC8 = 2100` (`aRecvFresh`, `8`),
  and `auHonCo = 111000` (every other constructor).
* `auTGdh_honResp_lenN_raw` / `auTGdh_honResp_lenN`: the raw / canonical handle step gives that
  bound at `L1 = auQL1 t`, `L2 = auQL2 t`, and keeps the state honest.
* `auTGdh_honResp_le_n_raw` / `auTGdh_honResp_le_n`: if the send plaintexts have equal length
  (`AuSendLenEq t`) and a nonempty receive `aeadCt` comes with `1568 ≤ |kemCt|`, then the encoded
  response is `≤ n` for any `n ≥ max q_cap (2 ^ 19)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonRespLenN

open _root_.SignalPqxdh (AuthQuery QueryBudget Setup)
open _root_.SignalPqxdh.Security.RAM (authGame)
open _root_.SignalPqxdh.Costed (authCodec authRT authRdec pqAuthSigAndDdhIface)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (authRespAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2ShadowStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindProgH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (BLen ValLev)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (valLev_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonQShp (AuSendLenEq auQL1 auQL2 auRecvKemLen
  auTGdh_qencLevHon auQL1_mul18_le auQL2_kem_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonQOut (auHonAnsP)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonest (AuTGdhHonestSt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonCertsN (auGdhHonRespShpN
  auGdhT_honHandle_postN)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonNoDh (auGdh_handle_noDh_raw)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth)

/-- Send-constructor (`5` / `6`) constant. -/
@[expose] def auHonC5 : ℕ := 224000

/-- `aRecvFresh` (`8`) constant. -/
@[expose] def auHonC8 : ℕ := 2100

/-- Constant for all other constructors. -/
@[expose] def auHonCo : ℕ := 111000

open _root_.MainSecurity (BitCodec)
in
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len)
in
private theorem eB {L1 L2 L3 L4 k : ℕ} (x : SignalPqxdh.Bytes)
    (h : x.length ≤ BLen.eval L1 L2 L3 L4 (BLen.const k)) :
    (BitCodec.encode x).length ≤ 9 * k + 1 := by
  rw [encode_bytes_len]
  simp only [BLen.eval, BLen.const] at h
  omega

open _root_.MainSecurity (BitCodec)
in
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len)
in
private theorem eB1 {L1 L2 L3 L4 c : ℕ} (x : SignalPqxdh.Bytes)
    (h : x.length ≤ BLen.eval L1 L2 L3 L4 ⟨c, 1, 0, 0, 0⟩) :
    (BitCodec.encode x).length ≤ 9 * c + 9 * L1 + 1 := by
  rw [encode_bytes_len]
  simp only [BLen.eval] at h
  omega

open _root_.MainSecurity (BitCodec)
in
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len)
in
private theorem eB2 {L1 L2 L3 L4 c : ℕ} (x : SignalPqxdh.Bytes)
    (h : x.length ≤ BLen.eval L1 L2 L3 L4 ⟨c, 0, 1, 0, 0⟩) :
    (BitCodec.encode x).length ≤ 9 * c + 9 * L2 + 1 := by
  rw [encode_bytes_len]
  simp only [BLen.eval] at h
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
/-- **Constructor-wise encoded length of `authRdec r` under `auGdhHonRespShpN`**, independent of
`L4`: send constructors cost `auHonC5 + 9 * L1`, `aRecvFresh` costs `auHonC8 + 9 * L2`, and all
others cost at most `auHonCo`. -/
theorem authRdec_encode_le_N {L1 L2 L3 L4 : ℕ} (r : authRT.denote)
    (hno : NoDhSecretsAuth r)
    (hv : ValLev L1 L2 L3 L4 authRespAtomicTy auGdhHonRespShpN r) :
    (BitCodec.encode (authRdec r)).length ≤
      max (auHonC5 + 9 * L1) (max (auHonC8 + 9 * L2) auHonCo) := by
  have hm1 : auHonC5 + 9 * L1 ≤ max (auHonC5 + 9 * L1) (max (auHonC8 + 9 * L2) auHonCo) :=
    le_max_left _ _
  have hm2 : auHonC8 + 9 * L2 ≤ max (auHonC5 + 9 * L1) (max (auHonC8 + 9 * L2) auHonCo) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hm3 : auHonCo ≤ max (auHonC5 + 9 * L1) (max (auHonC8 + 9 * L2) auHonCo) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  simp only [auHonC5, auHonC8, auHonCo] at hm1 hm2 hm3 ⊢
  generalize max (224000 + 9 * L1) (max (2100 + 9 * L2) 111000) = M at hm1 hm2 hm3 ⊢
  rcases r with u0 | ⟨a, b⟩ | pk | ⟨a, b⟩ | bnd | msg | ⟨dk, rk, ck, msg⟩ | u7 |
      ⟨dk, rk, ck, pt⟩ | dk | ⟨rk, ck⟩ | dh
  · cases u0
    change (BitCodec.encode (0 : Nat)).length ≤ _
    have := eN 0 (by decide); omega
  · obtain ⟨ha, hb⟩ := hv
    have e1 := eB (k := 2048) a ha
    have e2 := eB (k := 2048) b hb
    change (BitCodec.encode (1 : Nat) ++ BitCodec.encode (a : SignalPqxdh.Bytes) ++
      BitCodec.encode (b : SignalPqxdh.Bytes)).length ≤ _
    have ht := eN 1 (by decide)
    simp only [List.length_append]; omega
  · have e1 := eB (k := 2048) pk hv
    change (BitCodec.encode (2 : Nat) ++ BitCodec.encode (pk : SignalPqxdh.Bytes)).length ≤ _
    have ht := eN 2 (by decide)
    simp only [List.length_append]; omega
  · obtain ⟨ha, hb⟩ := hv
    have e1 := eB (k := 2048) a ha
    have e2 := eB (k := 2048) b hb
    change (BitCodec.encode (3 : Nat) ++ BitCodec.encode (a : SignalPqxdh.Bytes) ++
      BitCodec.encode (b : SignalPqxdh.Bytes)).length ≤ _
    have ht := eN 3 (by decide)
    simp only [List.length_append]; omega
  · obtain ⟨ik, spkId, spk, sig, opk, pqId, pqspk, pqsig⟩ := bnd
    obtain ⟨h1, -, h3, h4, h5, -, h7, h8⟩ := hv
    have e1 := eB (k := 2048) ik h1
    have e3 := eB (k := 2048) spk h3
    have e4 := eB (k := 2048) sig h4
    have e7 := eB (k := 2048) pqspk h7
    have e8 := eB (k := 2048) pqsig h8
    have u2 := eU spkId
    have u6 := eU pqId
    have hopkB : (BitCodec.encode (opk : Option (UInt32 × SignalPqxdh.Bytes))).length ≤
        33 + 9 * 2048 + 1 := by
      rcases opk with _ | ⟨uid, o⟩
      · simp [BitCodec.encode]
      · have ho := eB (k := 2048) o h5.2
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
    have e1 := eB (k := 2048) ikA h1
    have e2 := eB (k := 2048) ekA h2
    have e6 := eB (k := 2048) kem h6
    have e7 := eB (k := 2048) eph h7
    have e8 := eB (k := 16384) pq h8
    have e9 := eB1 (c := 64) ae h9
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
    have d1 := eB (k := 32) rk0 hd1
    have d2 := eB (k := 32) ck0 hd2
    have d3 := eB (k := 32) pq0 hd3
    have dr := eB (k := 32) rk hrk
    have dc := eB (k := 32) ck hck
    have e1 := eB (k := 2048) ikA h1
    have e2 := eB (k := 2048) ekA h2
    have e6 := eB (k := 2048) kem h6
    have e7 := eB (k := 2048) eph h7
    have e8 := eB (k := 16384) pq h8
    have e9 := eB1 (c := 64) ae h9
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
    have d1 := eB (k := 32) rk0 hd1
    have d2 := eB (k := 32) ck0 hd2
    have d3 := eB (k := 32) pq0 hd3
    have dr := eB (k := 32) rk hrk
    have dc := eB (k := 32) ck hck
    have dp := eB2 (c := 64) pt hpt
    change (BitCodec.encode (8 : Nat) ++ (BitCodec.encode (rk0 : SignalPqxdh.Bytes) ++
      BitCodec.encode (ck0 : SignalPqxdh.Bytes) ++ BitCodec.encode (pq0 : SignalPqxdh.Bytes)) ++
      BitCodec.encode (rk : SignalPqxdh.Bytes) ++ BitCodec.encode (ck : SignalPqxdh.Bytes) ++
      BitCodec.encode (pt : SignalPqxdh.Bytes)).length ≤ _
    have ht := eN 8 (by decide)
    simp only [List.length_append]
    omega
  · obtain ⟨rk0, ck0, pq0⟩ := dk
    obtain ⟨hd1, hd2, hd3⟩ := hv
    have d1 := eB (k := 32) rk0 hd1
    have d2 := eB (k := 32) ck0 hd2
    have d3 := eB (k := 32) pq0 hd3
    change (BitCodec.encode (9 : Nat) ++ (BitCodec.encode (rk0 : SignalPqxdh.Bytes) ++
      BitCodec.encode (ck0 : SignalPqxdh.Bytes) ++
      BitCodec.encode (pq0 : SignalPqxdh.Bytes))).length ≤ _
    have ht := eN 9 (by decide)
    simp only [List.length_append]
    omega
  · obtain ⟨hrk, hck⟩ := hv
    have dr := eB (k := 32) rk hrk
    have dc := eB (k := 32) ck hck
    change (BitCodec.encode (10 : Nat) ++ BitCodec.encode (rk : SignalPqxdh.Bytes) ++
      BitCodec.encode (ck : SignalPqxdh.Bytes)).length ≤ _
    have ht := eN 10 (by decide)
    simp only [List.length_append]
    omega
  · exact hno.elim
/-! ## Handle-step bounds -/

open _root_.MainSecurity (BitCodec)
in
/-- **Tight honest response length (raw `handle`).** Under any answer predicate implying
`auHonAnsP`, the response encodes in `≤ max (auHonC5 + 9 * auQL1 t) (max (auHonC8 + 9 * auQL2 t)
auHonCo)` bits and the state stays honest. -/
theorem auTGdh_honResp_lenN_raw (S : Setup) (b : QueryBudget) {q_cap : ℕ}
    (hL : q_cap / 9 ≤ 2 ^ 192) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ q_cap)
    {s : a1g2ShadowStTy.denote} (hs : AuTGdhHonestSt q_cap s)
    (A : AnsPred pqAuthSigAndDdhIface) (hA : ∀ g x y, A g x y → auHonAnsP g x y) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface A (wireEval (clampIn1 (a1g2KindProgH S b)).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil))),
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤
          max (auHonC5 + 9 * auQL1 t) (max (auHonC8 + 9 * auQL2 t) auHonCo) ∧
        AuTGdhHonestSt q_cap v.2 := by
  intro v hv
  obtain ⟨hsum, hxV⟩ := auTGdh_qencLevHon S t ht
  have hsum' : auQL1 t + auQL2 t + 0 ≤ q_cap / 9 := by omega
  have hL200 : auQL1 t + auQL2 t + 0 + q_cap / 9 ≤ 2 ^ 194 := by omega
  have H := auGdhT_honHandle_postN S b hL200 hsum' A hA
    (.cons s (.cons ((authCodec S).qenc t) .nil))
    ⟨valLev_mono (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl _ _ hs, hxV, trivial⟩ v hv
  exact ⟨authRdec_encode_le_N v.1 (auGdh_handle_noDh_raw S b A s _ v hv) H.1, H.2⟩

open _root_.MainSecurity (BitCodec)
in

/-- Arithmetic: the tight bound is `≤ n` under the guard-pass length facts. -/
theorem auHon_bound_le_n {S : Setup} {q_cap n : ℕ} (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ q_cap) (hq : q_cap ≤ n) (hn : 2 ^ 19 ≤ n)
    (heq : AuSendLenEq t) (hkem : auQL2 t = 0 ∨ 1568 ≤ auRecvKemLen t) :
    max (auHonC5 + 9 * auQL1 t) (max (auHonC8 + 9 * auQL2 t) auHonCo) ≤ n := by
  have h1 := auQL1_mul18_le t ht heq
  have h2 := auQL2_kem_le t ht
  simp only [auHonC5, auHonC8, auHonCo]
  refine max_le (by omega) (max_le ?_ (by omega))
  rcases hkem with h | h <;> omega

open _root_.MainSecurity (BitCodec)
in
/-- **Honest response `≤ n` (raw `handle`)** for guard-passing queries. -/
theorem auTGdh_honResp_le_n_raw (S : Setup) (b : QueryBudget) {q_cap n : ℕ}
    (hL : q_cap / 9 ≤ 2 ^ 192) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ q_cap)
    (hq : q_cap ≤ n) (hn : 2 ^ 19 ≤ n)
    (heq : AuSendLenEq t) (hkem : auQL2 t = 0 ∨ 1568 ≤ auRecvKemLen t)
    {s : a1g2ShadowStTy.denote} (hs : AuTGdhHonestSt q_cap s)
    (A : AnsPred pqAuthSigAndDdhIface) (hA : ∀ g x y, A g x y → auHonAnsP g x y) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface A (wireEval (clampIn1 (a1g2KindProgH S b)).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil))),
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ AuTGdhHonestSt q_cap v.2 := by
  intro v hv
  obtain ⟨h1, h2⟩ := auTGdh_honResp_lenN_raw S b hL t ht hs A hA v hv
  exact ⟨le_trans h1 (auHon_bound_le_n t ht hq hn heq hkem), h2⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonRespLenN
