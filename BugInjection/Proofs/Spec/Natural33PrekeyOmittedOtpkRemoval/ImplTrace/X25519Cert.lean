/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.DH.X25519
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealX25519 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.DefsI0
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Certified RFC 7748 X25519 Table Cache for `keepOpkHooks0`

Reuses `CompHooks0RealX25519` for the 6 setup keys already certified in `compI0`
(`ko[0,1,2,4,5,6] ↔ comp[0,4,3,1,2,5]`) and the 5 shared DH pairs `(0,2), (1,4), (2,4), (2,5), (5,6)`.
Certifies via `rfl_kernel` ONLY the **4 new keys** (`3 = opk`, `7,8,9 = session 2`) and the
**6 new unordered DH pairs** (`(3,4), (1,7), (2,7), (3,7), (2,8), (8,9)`, 12 ordered calls),
exporting `keepOpkLookupPub_eq_x25519Pubkey_of_secretIdx`, `koX25519PubFast = x25519PubFromSecretRef`,
and `koX25519DhFast = x25519Ref`.
-/

namespace Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.X25519Cert

open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoGames.Ratchet (X25519Fn)
open CryptoGames.LibsignalSession (PubKeyFn)
open CryptoGames.RFC7748 (
  decodeU255 x25519 x25519Basepoint x25519PubFromSecretRef x25519Pubkey x25519Ref
)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (leBytes)
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (bytesToNat)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0.Interp0 (compLookupPub compSecretIdx)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealX25519 (
  compLookupPub_eq_x25519Pubkey_of_secretIdx x25519DhFast x25519DhFast_eq_ref x25519Fast
  x25519Fast_eq x25519PubFast x25519PubFast_eq_ref
)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.DefsI0 (
  keepOpkDhByIdx keepOpkDhByIdx_length keepOpkLookupPub keepOpkPubOfIdx keepOpkPubOfIdx_length
  keepOpkPubOfOpt keepOpkSecretIdx
)

public section
set_option autoImplicit false

private theorem leBytes_bytesToNat : ∀ bs : HwBytes, leBytes bs.length (bytesToNat bs) = bs
  | [] => rfl
  | b :: bs => by
    have h1 : BitVec.ofNat 8 (b.toNat + 256 * bytesToNat bs) = b := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ofNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
    have h2 : (b.toNat + 256 * bytesToNat bs) / 256 = bytesToNat bs := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt b.isLt, Nat.zero_add]
    simp only [List.length_cons, leBytes, bytesToNat, h1, h2, leBytes_bytesToNat bs]

private theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih (v / 256)]

/-- The 10 recorded X25519 private-key `Nat` literals matching `keepOpkSecretIdx`. -/
@[expose] def koSecretNatOfIdx (i : Fin 10) : Nat :=
  match i.val with
  | 0 => 0x65385b1d0d73750ca8125bca3c7e3bf70682a12a5e17055929b1566240215318
  | 1 => 0x5e9c4282ed6763a8c28ebb7233e51d1950937b3041d5d4ac13ac2650f5f8df00
  | 2 => 0x6385622579df091d9039fcd19c5dd34f7a2af4f99132c5932ff0a06b4bd52080
  | 3 => 0x50d3ac1baf117679884e7a9ba22333d1b3c25ee9f8d35e9b51c966e0e8fe9258
  | 4 => 0x5ebeb27d522a4e8b1b9ec6ebbda97281992ffac69a7acd4c118e846ea93bc948
  | 5 => 0x66964f30e299608354c3ce2401e61e48206f8f36b8468efae8fb77c019042648
  | 6 => 0x5c7f85979eaf14f7fb49936bd882f71348114868c9e6902973986d357f2a7e20
  | 7 => 0x53be3b938e1c1bdc84ab9a4b668286edb5e044ad5e685c2894166463ea1f01b0
  | 8 => 0x59e9bde5ee77a98509b438f6c638d372edfb75b8af97ef748e856bd4be8d3700
  | _ => 0x77afc153a54759872d9a4b9c10f09b5f0804c96dfbc9bed6b27cc8d6e48e0aa8

/-- The 10 recorded 32-byte private keys indexed by `Fin 10`. -/
@[expose] def koSecretOfIdx (i : Fin 10) : HwBytes :=
  leBytes 32 (koSecretNatOfIdx i)

theorem koSecretOfIdx_length (i : Fin 10) : (koSecretOfIdx i).length = 32 :=
  leBytes_length 32 (koSecretNatOfIdx i)

private theorem ite_beq_some {n m : Nat} {a i : Fin 10} {rest : Option (Fin 10)}
    (h : (if n == m then some a else rest) = some i) :
    (n = m ∧ i = a) ∨ rest = some i := by
  cases hnm : (n == m)
  · rw [hnm] at h; exact Or.inr h
  · rw [hnm] at h; injection h with h'; exact Or.inl ⟨beq_iff_eq.mp hnm, h'.symm⟩

theorem keepOpkSecretIdx_some {s : HwBytes} {i : Fin 10} (h : keepOpkSecretIdx s = some i) :
    s = koSecretOfIdx i := by
  unfold keepOpkSecretIdx at h
  cases hlen : (s.length == 32)
  · rw [hlen] at h; cases h
  · rw [hlen] at h
    dsimp only at h
    have hsLen : s.length = 32 := beq_iff_eq.mp hlen
    have hnat : bytesToNat s = koSecretNatOfIdx i := by
      rcases ite_beq_some h with ⟨hn, rfl⟩ | h; · exact hn
      rcases ite_beq_some h with ⟨hn, rfl⟩ | h; · exact hn
      rcases ite_beq_some h with ⟨hn, rfl⟩ | h; · exact hn
      rcases ite_beq_some h with ⟨hn, rfl⟩ | h; · exact hn
      rcases ite_beq_some h with ⟨hn, rfl⟩ | h; · exact hn
      rcases ite_beq_some h with ⟨hn, rfl⟩ | h; · exact hn
      rcases ite_beq_some h with ⟨hn, rfl⟩ | h; · exact hn
      rcases ite_beq_some h with ⟨hn, rfl⟩ | h; · exact hn
      rcases ite_beq_some h with ⟨hn, rfl⟩ | h; · exact hn
      rcases ite_beq_some h with ⟨hn, rfl⟩ | h; · exact hn
      cases h
    have hle := leBytes_bytesToNat s
    rw [hsLen] at hle
    exact hle.symm.trans (congrArg (leBytes 32) hnat)

/-- Mapping from the 6 reused `keepOpk` key indices (`0,1,2,4,5,6`) to `CompHooks0RealX25519`. -/
@[expose] def koToCompIdx (i : Fin 10) : Option (Fin 12) :=
  match i.val with
  | 0 => some ⟨0, by decide⟩
  | 1 => some ⟨4, by decide⟩
  | 2 => some ⟨3, by decide⟩
  | 4 => some ⟨1, by decide⟩
  | 5 => some ⟨2, by decide⟩
  | 6 => some ⟨5, by decide⟩
  | _ => none

private theorem koReusedKeys_cert :
    ((List.finRange 10).all fun i =>
      match koToCompIdx i with
      | some ci =>
        decide (compSecretIdx (koSecretOfIdx i) = some ci) &&
        decide (keepOpkPubOfIdx i = compLookupPub (koSecretOfIdx i))
      | none => true) = true := by
  rfl_kernel

private theorem koNewKeys_cert :
    ((List.finRange 10).all fun i =>
      match koToCompIdx i with
      | some _ => true
      | none =>
        decide (x25519Fast (koSecretOfIdx i) x25519Basepoint = keepOpkPubOfIdx i)) = true := by
  rfl_kernel

theorem koPubOfIdx_eq_x25519Pubkey (i : Fin 10) :
    keepOpkPubOfIdx i = x25519Pubkey (koSecretOfIdx i) := by
  cases hmap : koToCompIdx i with
  | some ci =>
    have h := List.all_eq_true.mp koReusedKeys_cert i (List.mem_finRange i)
    rw [hmap] at h
    rcases (Bool.and_eq_true _ _).mp h with ⟨hidx, hpub⟩
    exact (of_decide_eq_true hpub).trans
      (compLookupPub_eq_x25519Pubkey_of_secretIdx (of_decide_eq_true hidx))
  | none =>
    have h := List.all_eq_true.mp koNewKeys_cert i (List.mem_finRange i)
    rw [hmap] at h
    exact (of_decide_eq_true h).symm.trans (x25519Fast_eq (koSecretOfIdx i) x25519Basepoint)

theorem keepOpkLookupPub_eq_x25519Pubkey_of_secretIdx {s : HwBytes} {i : Fin 10}
    (h : keepOpkSecretIdx s = some i) :
    keepOpkLookupPub s = x25519Pubkey s := by
  have hs := keepOpkSecretIdx_some h
  have h1 : keepOpkLookupPub s = keepOpkPubOfIdx i := congrArg keepOpkPubOfOpt h
  exact h1.trans ((koPubOfIdx_eq_x25519Pubkey i).trans (congrArg x25519Pubkey hs.symm))

/-- Certified table-accelerated `x25519PubFromSecretRef` covering all 10 `keepOpk` secrets. -/
@[expose] def koX25519PubFast : PubKeyFn :=
  fun sec =>
    match keepOpkSecretIdx sec.toList with
    | some i => ⟨keepOpkPubOfIdx i, keepOpkPubOfIdx_length i⟩
    | none => x25519PubFast sec

theorem koX25519PubFast_eq_ref : koX25519PubFast = x25519PubFromSecretRef := by
  funext sec
  unfold koX25519PubFast
  cases h : keepOpkSecretIdx sec.toList with
  | none =>
    exact congrFun x25519PubFast_eq_ref sec
  | some i =>
    apply List.Vector.eq
    change keepOpkPubOfIdx i = x25519 sec.toList x25519Basepoint
    have hs := keepOpkSecretIdx_some h
    exact (koPubOfIdx_eq_x25519Pubkey i).trans
      (congrArg (x25519 · x25519Basepoint) hs.symm)

/-- Canonical 255-bit Montgomery `u`-coordinates for the 10 recorded `keepOpk` public keys. -/
@[expose] def koCanonicalU (j : Fin 10) : Nat :=
  match j.val with
  | 0 => 0x3c01432d659f6956d79efdb84cf363bd3effef89cb39f4513184d598b479f75a
  | 1 => 0x627fac8bff0348b0c032b515e585e882aa28244c58ceadfb6f2c8876f3506df7
  | 2 => 0x1814e39f6c4912ea4cff03837272d451a1ac17771cbf3a0572c2e6bc9688b8b6
  | 3 => 0x6cba89463eb2e05bebc06390da60875aacb73b851d26c5847df4b32d74a1731a
  | 4 => 0x4dc349100e5b5e487b92852d337badcba1b1139305b83213f7868f2c4f90bbab
  | 5 => 0x3fd3bf370a6f0d82bce23a6bc81073a3968030a12fd4407213598fb0a385fc5b
  | 6 => 0xdf1b9cfdb6f1beecfab864aec3b00d301fabcf8efbdadae64b8f3ce0a70062a
  | 7 => 0x7fd311467832b27536564251c164a3c9f80a6fe3b54a583faa918c941d72d992
  | 8 => 0x249d967dbe713b158c12ae20b7f2ed4ab66cc4b83da3630625a93f7cf10e5923
  | _ => 0x24664af2be8c2dde217b8c737541cf8a8abee378a4a963987cf4ac0d8aef5dad

@[expose] def koCanonicalPointIdxOfU (u : Nat) : Option (Fin 10) :=
  (List.finRange 10).find? (fun j => u == koCanonicalU j)

private theorem koPubU_cert :
    ((List.finRange 10).all fun j =>
      decide (koCanonicalU j = decodeU255 (keepOpkPubOfIdx j))) = true := by
  rfl_kernel

private theorem koCanonicalPointIdxOfU_some {u : Nat} {j : Fin 10}
    (h : koCanonicalPointIdxOfU u = some j) :
    u = decodeU255 (keepOpkPubOfIdx j) := by
  unfold koCanonicalPointIdxOfU at h
  have hpred : (u == koCanonicalU j) = true :=
    @List.find?_some _ (fun k => u == koCanonicalU k) _ _ h
  have hu : u = koCanonicalU j := beq_iff_eq.mp hpred
  have hj := of_decide_eq_true (List.all_eq_true.mp koPubU_cert j (List.mem_finRange j))
  exact hu.trans hj

/-- Selector for the 6 new unordered DH pairs hit in `N33PrekeyOmittedOtpkRemovalCli` (`12` ordered pairs).
The other 5 hit pairs `(0,2), (1,4), (2,4), (2,5), (5,6)` are already cached in `x25519DhFast`. -/
@[expose] def koDhCertPair (i j : Fin 10) : Bool :=
  let lo := min i.val j.val
  let hi := max i.val j.val
  (lo == 3 && hi == 4) ||
  (lo == 1 && hi == 7) ||
  (lo == 2 && hi == 7) ||
  (lo == 3 && hi == 7) ||
  (lo == 2 && hi == 8) ||
  (lo == 8 && hi == 9)

private theorem koDhPairs_cert :
    ((List.finRange 10).all fun i =>
      (List.finRange 10).all fun j =>
        !(koDhCertPair i j) ||
        decide (x25519Fast (koSecretOfIdx i) (keepOpkPubOfIdx j) = keepOpkDhByIdx i j)) = true := by
  rfl_kernel

private theorem koDhPairs_cert_at {i j : Fin 10} (hp : koDhCertPair i j = true) :
    x25519Fast (koSecretOfIdx i) (keepOpkPubOfIdx j) = keepOpkDhByIdx i j := by
  have hi := List.all_eq_true.mp koDhPairs_cert i (List.mem_finRange i)
  have hij := List.all_eq_true.mp hi j (List.mem_finRange j)
  rw [hp] at hij
  exact of_decide_eq_true hij

/-- Certified table-accelerated `x25519Ref` covering all 11 DH pairs hit in `N33PrekeyOmittedOtpkRemovalCli`
(6 new pairs checked here + 5 reused pairs via `CompHooks0RealX25519.x25519DhFast`). -/
@[expose] def koX25519DhFast : X25519Fn :=
  fun sec pub =>
    match keepOpkSecretIdx sec.toList, koCanonicalPointIdxOfU (decodeU255 pub.toList) with
    | some i, some j =>
      if koDhCertPair i j then
        ⟨keepOpkDhByIdx i j, keepOpkDhByIdx_length i j⟩
      else
        x25519DhFast sec pub
    | _, _ =>
      x25519DhFast sec pub

theorem koX25519DhFast_eq_ref : koX25519DhFast = x25519Ref := by
  funext sec pub
  unfold koX25519DhFast
  cases hs : keepOpkSecretIdx sec.toList with
  | none =>
    exact congrFun (congrFun x25519DhFast_eq_ref sec) pub
  | some i =>
    cases hp : koCanonicalPointIdxOfU (decodeU255 pub.toList) with
    | none =>
      exact congrFun (congrFun x25519DhFast_eq_ref sec) pub
    | some j =>
      dsimp only
      cases hcert : koDhCertPair i j with
      | false =>
        exact congrFun (congrFun x25519DhFast_eq_ref sec) pub
      | true =>
        apply List.Vector.eq
        change keepOpkDhByIdx i j = x25519 sec.toList pub.toList
        have hsec := keepOpkSecretIdx_some hs
        have hpub := koCanonicalPointIdxOfU_some hp
        have hdh := koDhPairs_cert_at hcert
        have hx : x25519 (koSecretOfIdx i) (keepOpkPubOfIdx j) = x25519 sec.toList pub.toList := by
          unfold x25519
          rw [← hsec, ← hpub]
        exact hdh.symm.trans ((x25519Fast_eq (koSecretOfIdx i) (keepOpkPubOfIdx j)).trans hx)

end

end Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.X25519Cert
