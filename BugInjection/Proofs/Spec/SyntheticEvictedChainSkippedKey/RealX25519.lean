/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.DH.X25519
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.DefsI0 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealX25519 -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealX25519Pub
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealX25519Dh0
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealX25519Dh1

/-!
# Certified RFC 7748 X25519 Table Cache for `EvictedChainSkippedKeyCli`

Combines the decoupled `rfl_kernel` shards (`RealX25519Pub`, `RealX25519Dh0`, `RealX25519Dh1`)
covering all 16 clamped secrets (`Fin 16`), their RFC 7748 public keys (`evictedPubOfIdx`),
and all 15 active symmetric DH pairs `(0,2), (1,3), (2,3), (2,4), (4,5)..(14,15)`.
Exports `evictedSecretIdx_eq_secBytes`, `evictedLookupPub_eq_x25519Pubkey_of_secretIdx`,
`evictedX25519PubFast`, `evictedX25519PubFast_eq_ref`, `evictedX25519DhFast`, and
`evictedX25519DhFast_eq_ref`. Performs zero `rfl_kernel` ladders itself.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealX25519

open CryptoGames.LibsignalSession (PubKeyFn)
open CryptoGames.Ratchet (X25519Fn)
open CryptoGames.RFC7748 (
  decodeU255 x25519 x25519Basepoint x25519PubFromSecretRef x25519Pubkey x25519Ref
)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (leBytes)
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (bytesToNat)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealX25519 (
  x25519Fast x25519Fast_eq x25519Fast_length
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsI0 (
  evictedDhByIdx evictedDhByIdx_length evictedLookupPub evictedPubOfIdx
  evictedPubOfIdx_length evictedPubOfOpt evictedSecretIdx
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealX25519Pub (canonicalU keys_cert pubBytes secBytes secNat)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealX25519Dh0 (dh_0_2 dh_2_0 dh_1_3 dh_3_1 dh_2_3 dh_3_2 dh_2_4 dh_4_2 dh_4_5 dh_5_4 dh_5_6 dh_6_5 dh_6_7 dh_7_6 dh_7_8 dh_8_7 dh_8_9 dh_9_8)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealX25519Dh1 (dh_9_10 dh_10_9 dh_10_11 dh_11_10 dh_11_12 dh_12_11 dh_12_13 dh_13_12 dh_13_14 dh_14_13 dh_14_15 dh_15_14)
open VerifiedLibraries.Common (clampScalar)

public section
set_option autoImplicit false

private theorem leBytes_bytesToNat_local : ∀ bs : HwBytes, leBytes bs.length (bytesToNat bs) = bs
  | [] => rfl
  | b :: bs => by
    have hlt : b.toNat < 256 := b.isLt
    have h1 : BitVec.ofNat 8 (b.toNat + 256 * bytesToNat bs) = b := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      omega
    have h2 : (b.toNat + 256 * bytesToNat bs) / 256 = bytesToNat bs := by omega
    simp only [List.length_cons, leBytes, bytesToNat, h1, h2, leBytes_bytesToNat_local bs]

@[expose] def evictedSecNat (i : Fin 16) : Nat :=
  match i.val with
  | 0 => 0x65385b1d0d73750ca8125bca3c7e3bf70682a12a5e17055929b1566240215318
  | 1 => 0x5e9c4282ed6763a8c28ebb7233e51d1950937b3041d5d4ac13ac2650f5f8df00
  | 2 => 0x6385622579df091d9039fcd19c5dd34f7a2af4f99132c5932ff0a06b4bd52080
  | 3 => 0x5ebeb27d522a4e8b1b9ec6ebbda97281992ffac69a7acd4c118e846ea93bc948
  | 4 => 0x66964f30e299608354c3ce2401e61e48206f8f36b8468efae8fb77c019042648
  | 5 => 0x57904732f1bc41dd3191d85cef29f61ab333f1de246c0abcddcea107072d8550
  | 6 => 0x58baa6d6b82ec49a37fe1082ccf397e5d48f29e208dffc4beb01bffe1aa79950
  | 7 => 0x7599def579678f793d17bfa4d0db9d626035fccdadd3d8e4759b35eaf6c2da08
  | 8 => 0x6ca66941f779b6dfd783e5be92f36f357a2c0df73dba180da59759d7ac7ee8a8
  | 9 => 0x7ab96faeb8bb35f4df5632246358c5e535a3cd3e82f2d20485fd23477fd7a348
  | 10 => 0x44fee0c5fe38fe45d19634e04d985437210dddca13203719935c91bf9f1e4698
  | 11 => 0x7158c9d0ee929e19955f3885cbc39b16521866c8710ca1293668f94ac25d1ef8
  | 12 => 0x64f3d1f254b205c98b0f68af93eb3bab2c0cea6681f44bd72d39ecee087f99e8
  | 13 => 0x5091e46c8a462fafa36f7cd4701d28a9af37bdd2ec8556c2efaeba78adf3fe10
  | 14 => 0x51f6004c25efd78deca62602331a243772cbd56f6f37b952d8721c97b87fefe8
  | _ => 0x66e22059750f93dd3088c0266cc3be301c13adb2a7842c190c7fc19c19164668

@[expose] def evictedSecBytes (i : Fin 16) : HwBytes :=
  leBytes 32 (evictedSecNat i)

@[expose] def evictedCanonicalU (j : Fin 16) : Nat :=
  match j.val with
  | 0 => 0x3c01432d659f6956d79efdb84cf363bd3effef89cb39f4513184d598b479f75a
  | 1 => 0x627fac8bff0348b0c032b515e585e882aa28244c58ceadfb6f2c8876f3506df7
  | 2 => 0x1814e39f6c4912ea4cff03837272d451a1ac17771cbf3a0572c2e6bc9688b8b6
  | 3 => 0x4dc349100e5b5e487b92852d337badcba1b1139305b83213f7868f2c4f90bbab
  | 4 => 0x3fd3bf370a6f0d82bce23a6bc81073a3968030a12fd4407213598fb0a385fc5b
  | 5 => 0x4a0f460fe301182fc1f6649d265293f6015b9d019228dea3dd6c6dab69c19b00
  | 6 => 0x31a193d2d1dc63dd261d38fbf84e92cb27fedda510a9f301e2e9f33292755d8b
  | 7 => 0x2d1ef979d09ad8d12aaf718716a3749d3f803d4692788d23f063c6eac5c77d9b
  | 8 => 0x5c65bf5107c81941152795f6dd56dfb6209c462f5b5f1d21a44e96e24cece8f4
  | 9 => 0x7c0e10b00809707b115a4c64e94f790efbe4807883c50d7ef7e577808154bbea
  | 10 => 0x18afcd3b2c45a6e31513c147125cebd8d36c51224a16162a08e1133ddb4adde7
  | 11 => 0x749b1fbb508f1add1ef2300ed875e28b197eed8a81275c1e88eaf963c2e6c0ae
  | 12 => 0x775b26c0639d006eeee088cf6ce8a4c11e608beea345328b0e3018913401068b
  | 13 => 0x1dfa6a8312923fc0a5dea23acd80e95ab1ab9034286f199aba42da1f4d4b0c93
  | 14 => 0x4b52caeff9817db663605252f70d8c479b7c027de60916a16d63da853be8e423
  | _ => 0x4cac1f601c3e378f9354e009959e2521abb842c84b16e2865c5234d3a4dc5ccc

@[expose] def evictedDhCertPair (i j : Fin 16) : Bool :=
  let lo := min i.val j.val
  let hi := max i.val j.val
  (lo == 0 && hi == 2) ||
  (lo == 1 && hi == 3) ||
  (lo == 2 && hi == 3) ||
  (lo == 2 && hi == 4) ||
  (lo == 4 && hi == 5) ||
  (lo == 5 && hi == 6) ||
  (lo == 6 && hi == 7) ||
  (lo == 7 && hi == 8) ||
  (lo == 8 && hi == 9) ||
  (lo == 9 && hi == 10) ||
  (lo == 10 && hi == 11) ||
  (lo == 11 && hi == 12) ||
  (lo == 12 && hi == 13) ||
  (lo == 13 && hi == 14) ||
  (lo == 14 && hi == 15)

private theorem secNat_eq (i : Fin 16) : secNat i = evictedSecNat i := by
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | _ + 16, h => exact absurd h (by omega)

private theorem canonicalU_eq (j : Fin 16) : canonicalU j = evictedCanonicalU j := by
  rcases j with ⟨v, hv⟩
  match v, hv with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | _ + 16, h => exact absurd h (by omega)

private theorem pubBytes_eq (j : Fin 16) : pubBytes j = evictedPubOfIdx j := by
  rcases j with ⟨v, hv⟩
  match v, hv with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | _ + 16, h => exact absurd h (by omega)

private theorem setupKeys_cert_at (i : Fin 16) :
    clampScalar (evictedSecBytes i) = evictedSecNat i ∧
    x25519 (evictedSecBytes i) x25519Basepoint = evictedPubOfIdx i ∧
    evictedCanonicalU i = decodeU255 (evictedPubOfIdx i) := by
  have h := keys_cert i
  have hs : secBytes i = evictedSecBytes i := congrArg (leBytes 32) (secNat_eq i)
  rw [hs, secNat_eq i, canonicalU_eq i, pubBytes_eq i] at h
  exact h

private theorem min_max_eq {a b x y : Nat} (h : ((min a b == x) && (max a b == y)) = true) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  have hmin : min a b = x := beq_iff_eq.mp h1
  have hmax : max a b = y := beq_iff_eq.mp h2
  omega

private theorem pair_cases {i j : Fin 16} {x y sx sy px py out : Nat}
    (hx : x < 16) (hy : y < 16)
    (h : ((min i.val j.val == x) && (max i.val j.val == y)) = true)
    (hxy : x25519 (leBytes 32 sx) (leBytes 32 py) = leBytes 32 out)
    (hyx : x25519 (leBytes 32 sy) (leBytes 32 px) = leBytes 32 out)
    (hsx : evictedSecNat ⟨x, hx⟩ = sx := by rfl)
    (hsy : evictedSecNat ⟨y, hy⟩ = sy := by rfl)
    (hpx : evictedPubOfIdx ⟨x, hx⟩ = leBytes 32 px := by rfl)
    (hpy : evictedPubOfIdx ⟨y, hy⟩ = leBytes 32 py := by rfl)
    (hxy_out : evictedDhByIdx ⟨x, hx⟩ ⟨y, hy⟩ = leBytes 32 out := by rfl)
    (hyx_out : evictedDhByIdx ⟨y, hy⟩ ⟨x, hx⟩ = leBytes 32 out := by rfl) :
    x25519 (evictedSecBytes i) (evictedPubOfIdx j) = evictedDhByIdx i j := by
  rcases min_max_eq h with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · have hi' : i = ⟨x, hx⟩ := Fin.ext hi
    have hj' : j = ⟨y, hy⟩ := Fin.ext hj
    subst hi'; subst hj'
    unfold evictedSecBytes
    rw [hsx, hpy, hxy_out]
    exact hxy
  · have hi' : i = ⟨y, hy⟩ := Fin.ext hi
    have hj' : j = ⟨x, hx⟩ := Fin.ext hj
    subst hi'; subst hj'
    unfold evictedSecBytes
    rw [hsy, hpx, hyx_out]
    exact hyx

private theorem or_split {p q : Bool} {P : Prop} (h : (p || q) = true)
    (hq : q = true → P) (hp : p = true → P) : P :=
  ((Bool.or_eq_true p q).mp h).elim hp hq

private theorem dhPairs_cert_at {i j : Fin 16} (hp : evictedDhCertPair i j = true) :
    x25519 (evictedSecBytes i) (evictedPubOfIdx j) = evictedDhByIdx i j := by
  unfold evictedDhCertPair at hp
  dsimp only at hp
  refine or_split hp (fun h => pair_cases (by decide : 14 < 16) (by decide : 15 < 16) h dh_14_15 dh_15_14) fun hp => ?_
  refine or_split hp (fun h => pair_cases (by decide : 13 < 16) (by decide : 14 < 16) h dh_13_14 dh_14_13) fun hp => ?_
  refine or_split hp (fun h => pair_cases (by decide : 12 < 16) (by decide : 13 < 16) h dh_12_13 dh_13_12) fun hp => ?_
  refine or_split hp (fun h => pair_cases (by decide : 11 < 16) (by decide : 12 < 16) h dh_11_12 dh_12_11) fun hp => ?_
  refine or_split hp (fun h => pair_cases (by decide : 10 < 16) (by decide : 11 < 16) h dh_10_11 dh_11_10) fun hp => ?_
  refine or_split hp (fun h => pair_cases (by decide : 9 < 16) (by decide : 10 < 16) h dh_9_10 dh_10_9) fun hp => ?_
  refine or_split hp (fun h => pair_cases (by decide : 8 < 16) (by decide : 9 < 16) h dh_8_9 dh_9_8) fun hp => ?_
  refine or_split hp (fun h => pair_cases (by decide : 7 < 16) (by decide : 8 < 16) h dh_7_8 dh_8_7) fun hp => ?_
  refine or_split hp (fun h => pair_cases (by decide : 6 < 16) (by decide : 7 < 16) h dh_6_7 dh_7_6) fun hp => ?_
  refine or_split hp (fun h => pair_cases (by decide : 5 < 16) (by decide : 6 < 16) h dh_5_6 dh_6_5) fun hp => ?_
  refine or_split hp (fun h => pair_cases (by decide : 4 < 16) (by decide : 5 < 16) h dh_4_5 dh_5_4) fun hp => ?_
  refine or_split hp (fun h => pair_cases (by decide : 2 < 16) (by decide : 4 < 16) h dh_2_4 dh_4_2) fun hp => ?_
  refine or_split hp (fun h => pair_cases (by decide : 2 < 16) (by decide : 3 < 16) h dh_2_3 dh_3_2) fun hp => ?_
  refine or_split hp (fun h => pair_cases (by decide : 1 < 16) (by decide : 3 < 16) h dh_1_3 dh_3_1) fun hp => ?_
  exact pair_cases (by decide : 0 < 16) (by decide : 2 < 16) hp dh_0_2 dh_2_0

private theorem ite_beq_some16 {n m : Nat} {a i : Fin 16} {rest : Option (Fin 16)}
    (h : (if n == m then some a else rest) = some i) :
    (n = m ∧ i = a) ∨ rest = some i := by
  cases hnm : (n == m)
  · rw [hnm] at h; exact Or.inr h
  · rw [hnm] at h; injection h with h'; exact Or.inl ⟨beq_iff_eq.mp hnm, h'.symm⟩

theorem evictedSecretIdx_eq_secBytes {s : HwBytes} {i : Fin 16}
    (h : evictedSecretIdx s = some i) :
    s = evictedSecBytes i := by
  unfold evictedSecretIdx at h
  cases hlen : (s.length == 32)
  · rw [hlen] at h; cases h
  · rw [hlen] at h; dsimp only at h
    have hsLen : s.length = 32 := beq_iff_eq.mp hlen
    have hn : bytesToNat s = evictedSecNat i := by
      rcases ite_beq_some16 h with ⟨hn, rfl⟩ | h; · exact hn
      rcases ite_beq_some16 h with ⟨hn, rfl⟩ | h; · exact hn
      rcases ite_beq_some16 h with ⟨hn, rfl⟩ | h; · exact hn
      rcases ite_beq_some16 h with ⟨hn, rfl⟩ | h; · exact hn
      rcases ite_beq_some16 h with ⟨hn, rfl⟩ | h; · exact hn
      rcases ite_beq_some16 h with ⟨hn, rfl⟩ | h; · exact hn
      rcases ite_beq_some16 h with ⟨hn, rfl⟩ | h; · exact hn
      rcases ite_beq_some16 h with ⟨hn, rfl⟩ | h; · exact hn
      rcases ite_beq_some16 h with ⟨hn, rfl⟩ | h; · exact hn
      rcases ite_beq_some16 h with ⟨hn, rfl⟩ | h; · exact hn
      rcases ite_beq_some16 h with ⟨hn, rfl⟩ | h; · exact hn
      rcases ite_beq_some16 h with ⟨hn, rfl⟩ | h; · exact hn
      rcases ite_beq_some16 h with ⟨hn, rfl⟩ | h; · exact hn
      rcases ite_beq_some16 h with ⟨hn, rfl⟩ | h; · exact hn
      rcases ite_beq_some16 h with ⟨hn, rfl⟩ | h; · exact hn
      rcases ite_beq_some16 h with ⟨hn, rfl⟩ | h; · exact hn
      cases h
    have hrt := leBytes_bytesToNat_local s
    rw [hsLen, hn] at hrt
    exact hrt.symm

theorem evictedLookupPub_eq_x25519Pubkey_of_secretIdx {s : HwBytes} {i : Fin 16}
    (h : evictedSecretIdx s = some i) :
    evictedLookupPub s = x25519Pubkey s := by
  have hs := evictedSecretIdx_eq_secBytes h
  rcases setupKeys_cert_at i with ⟨_, hpub, _⟩
  have h1 : evictedLookupPub s = evictedPubOfIdx i := congrArg evictedPubOfOpt h
  rw [h1, ← hpub, ← hs]
  rfl

@[expose] def evictedSecIdxOfNat (k : Nat) : Option (Fin 16) :=
  (List.finRange 16).find? (fun i => k == evictedSecNat i)

@[expose] def evictedCanonicalPointIdxOfU (u : Nat) : Option (Fin 16) :=
  (List.finRange 16).find? (fun j => u == evictedCanonicalU j)

private theorem evictedSecIdxOfNat_some {k : Nat} {i : Fin 16}
    (h : evictedSecIdxOfNat k = some i) : k = evictedSecNat i := by
  unfold evictedSecIdxOfNat at h
  exact beq_iff_eq.mp (@List.find?_some _ (fun j => k == evictedSecNat j) _ _ h)

private theorem evictedCanonicalPointIdxOfU_some {u : Nat} {j : Fin 16}
    (h : evictedCanonicalPointIdxOfU u = some j) : u = decodeU255 (evictedPubOfIdx j) := by
  unfold evictedCanonicalPointIdxOfU at h
  have hu : u = evictedCanonicalU j :=
    beq_iff_eq.mp (@List.find?_some _ (fun k => u == evictedCanonicalU k) _ _ h)
  exact hu.trans (setupKeys_cert_at j).2.2

@[expose] def evictedX25519PubFast : PubKeyFn :=
  fun sec =>
    let k := clampScalar sec.toList
    match evictedSecIdxOfNat k with
    | some i => ⟨evictedPubOfIdx i, evictedPubOfIdx_length i⟩
    | none =>
      ⟨x25519Fast sec.toList x25519Basepoint, x25519Fast_length sec.toList x25519Basepoint⟩

theorem evictedX25519PubFast_eq_ref : evictedX25519PubFast = x25519PubFromSecretRef := by
  funext sec
  apply List.Vector.eq
  unfold evictedX25519PubFast x25519PubFromSecretRef
  dsimp only
  cases h : evictedSecIdxOfNat (clampScalar sec.toList) with
  | some i =>
    change evictedPubOfIdx i = x25519 sec.toList x25519Basepoint
    have hk := evictedSecIdxOfNat_some h
    rcases setupKeys_cert_at i with ⟨hcs, hpub, _⟩
    have hx : x25519 (evictedSecBytes i) x25519Basepoint = x25519 sec.toList x25519Basepoint := by
      unfold x25519; rw [hcs, hk]
    exact hpub.symm.trans hx
  | none =>
    exact x25519Fast_eq sec.toList x25519Basepoint

@[expose] def evictedX25519DhFast : X25519Fn :=
  fun sec pub =>
    let k := clampScalar sec.toList
    let u := decodeU255 pub.toList
    match evictedSecIdxOfNat k, evictedCanonicalPointIdxOfU u with
    | some i, some j =>
      if evictedDhCertPair i j then
        ⟨evictedDhByIdx i j, evictedDhByIdx_length i j⟩
      else
        ⟨x25519Fast sec.toList pub.toList, x25519Fast_length sec.toList pub.toList⟩
    | _, _ =>
      ⟨x25519Fast sec.toList pub.toList, x25519Fast_length sec.toList pub.toList⟩

theorem evictedX25519DhFast_eq_ref : evictedX25519DhFast = x25519Ref := by
  funext sec pub
  apply List.Vector.eq
  unfold evictedX25519DhFast x25519Ref
  dsimp only
  cases hs : evictedSecIdxOfNat (clampScalar sec.toList) with
  | none => exact x25519Fast_eq sec.toList pub.toList
  | some i =>
    cases hp : evictedCanonicalPointIdxOfU (decodeU255 pub.toList) with
    | none => exact x25519Fast_eq sec.toList pub.toList
    | some j =>
      by_cases hcert : evictedDhCertPair i j = true
      · simp only [hcert, ↓reduceIte]
        change evictedDhByIdx i j = x25519 sec.toList pub.toList
        have hk := evictedSecIdxOfNat_some hs
        have hu := evictedCanonicalPointIdxOfU_some hp
        have hdh := dhPairs_cert_at hcert
        have hcs := (setupKeys_cert_at i).1
        have hx : x25519 (evictedSecBytes i) (evictedPubOfIdx j) = x25519 sec.toList pub.toList := by
          unfold x25519; rw [hcs, hk, ← hu]
        exact hdh.symm.trans hx
      · simp only [Bool.not_eq_true] at hcert
        simp only [hcert, Bool.false_eq_true, ↓reduceIte]
        exact x25519Fast_eq sec.toList pub.toList

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealX25519
