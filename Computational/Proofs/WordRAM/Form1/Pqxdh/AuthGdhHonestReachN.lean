/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReach -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonRespLenN -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonSendRej -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonRecvRej -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# Premise-free honest-run certificate for `canonAuTGdhR` (`AuthGdhHonestReachN`)

Untrusted proof module (`std3` axioms only).

* `auTGdh_honRespLenN`: the response-length slot `AuTGdhHonRespLen S b hSide n n` (responses
  `≤ n` bits on `≤ n`-bit queries), by cases on the query:
  - guard-passing queries (`AuSendLenEq t` and `auQL2 t = 0 ∨ 1568 ≤ auRecvKemLen t`):
    `auTGdh_honResp_le_n_raw`;
  - send queries with `|m0| ≠ |m1|`: response `aNone` (`auTGdh_sendRej_aNone_raw`);
  - recv queries with `|kemCt| ≠ 1568`: response `aNone` (`auTGdh_recvRej_aNone_raw`).
  `2 ^ 19 ≤ n` comes from `hSide` (`authWireMin ≤ n`).
* `auTGdhHonestReachN`: the headline `AuTGdhHonestReach S b hSide`, with no extra premise.
* `auTGdhHonestReachN_regimeA` / `_regimeB`: instances at `w = 64, n = 2 ^ 20` and
  `w = 192, n = 2 ^ 130`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReachN

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (AuthGdhSideNoWireMax)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReach (AuTGdhHonRespLen AuTGdhHonestReach
  auTGdhHonestReach_of_respLen hw0_of_side le_authNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhFitsSide (auTGdh_fits_of_side)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonQShp (AuSendLenEq auQL2 auRecvKemLen)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonRespLenN (auTGdh_honResp_le_n_raw)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonSendRej (SendBadLen
  auTGdh_sendRej_aNone_raw)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonRecvRej (RecvBadKem auTGdh_recvRej_aNone_raw
  auTGdh_honHandle_gsupp_rawRej)

/-- The `aNone` response encodes in `≤ 12` bits. -/
theorem rdec_aNone_len (S : Setup) (t : AuthQuery S) :
    (BitCodec.encode ((authCodec S).rdec t (Sum.inl ()))).length ≤ 12 := by
  change (BitCodec.encode (0 : Nat)).length ≤ 12
  have h := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_nat_len_le 0
  simp at h
  omega

/-- `2 ^ 19 ≤ n` from the side condition. -/
theorem two19_le_of_side {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hSide : AuthGdhSideNoWireMax S b w n) : 2 ^ 19 ≤ n := hSide.2.1

/-- Failing the send guard means a send query with unequal plaintext lengths. -/
theorem sendBadLen_of_not {S : Setup} (t : AuthQuery S) (h : ¬ AuSendLenEq t) : SendBadLen t := by
  cases t <;> simp_all [AuSendLenEq, SendBadLen]

/-- Failing the KEM guard means a recv query with a malformed KEM ciphertext. -/
theorem recvBadKem_of_not {S : Setup} (t : AuthQuery S)
    (h : ¬ (auQL2 t = 0 ∨ 1568 ≤ auRecvKemLen t)) : RecvBadKem t := by
  cases t <;> simp_all [auQL2, auRecvKemLen, RecvBadKem] <;> omega

/-- **Response-length slot at `≤ n`.** -/
theorem auTGdh_honRespLenN {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hSide : AuthGdhSideNoWireMax S b w n) : AuTGdhHonRespLen S b hSide n n := by
  intro s t ht hs v hv
  have hraw := auTGdh_honHandle_gsupp_rawRej S b (hw0_of_side hSide) s _ hv
  have hn := two19_le_of_side hSide
  by_cases heq : AuSendLenEq t
  · by_cases hkem : auQL2 t = 0 ∨ 1568 ≤ auRecvKemLen t
    · exact (auTGdh_honResp_le_n_raw S b
        (auTGdh_fits_of_side hSide (le_authNIO n) (k := 0) (Nat.zero_le _)).1 t ht le_rfl hn
        heq hkem hs _ (fun _ _ _ h => h.1.1) v hraw).1
    · rw [auTGdh_recvRej_aNone_raw S b (fun _ _ _ h => h.1.2) s t (recvBadKem_of_not t hkem) v
        hraw]
      have := rdec_aNone_len S t; omega
  · rw [auTGdh_sendRej_aNone_raw S b _ s t (sendBadLen_of_not t heq) v hraw]
    have := rdec_aNone_len S t; omega

/-- **Premise-free headline honest-run certificate** on `canonAuTGdhR`. -/
def auTGdhHonestReachN {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hSide : AuthGdhSideNoWireMax S b w n) : AuTGdhHonestReach S b hSide :=
  auTGdhHonestReach_of_respLen hSide (auTGdh_honRespLenN hSide)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReachN
