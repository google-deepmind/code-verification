/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString

import ProofLib.Arm64.Sep.Tactics

/-!
# Separation-Logic Buffer Repack & Splitting Helpers for `std::string` (`VerifiedLibraries.Libcxx.Proofs.Containers.StringRepack`)

Reusable spatial lemmas for manipulating LLVM `22.1.8` `libc++` ABI v1 `basic_string<char>`
objects during symbolic execution and ProofLib V5 proofs:
- Byte-slice and uninitialized-slot splitting (`ptsTo_split_at_byte`, `uninit24_split_*`,
  `uninit_cap_split_*`).
- SSO buffer joining, word-view splitting, 16+8 vector copy/move views, repacking, and
  reclamation (`sso_buf_*`, `sso_raw24_split_16_8`, `sso_raw16_8_to_stringAt`).
- Long-mode unpack/pack, in-capacity append buffer framing, shrink repack, 16+8 header join,
  and heap/header teardown (`unpack_libcppStringLong`, `pack_libcppStringLong`,
  `prepare_string_buf_append`, `finish_string_buf_append`, `long_buf_*`, `long_hdr_*`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx

open AtomSep
open Arm64

private theorem bv64_add_ofNat_add (base : BitVec 64) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## 1. Byte-Slice & Uninitialized-Slot Splitting -/

/-- Split a `ptsTo` byte slice of arbitrary fraction `dq` around index `k`. -/
theorem ptsTo_split_at_byte_dq (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 8)) (k : Nat)
    (hk : k < xs.length) (h64 : xs.length ≤ 2 ^ 64) :
    ptsTo base dq xs =
      (ptsTo base dq (xs.take k) ∗
       ptsToU8 (base + BitVec.ofNat 64 k) dq (xs[k]'hk) ∗
       ptsTo (base + BitVec.ofNat 64 (k + 1)) dq (xs.drop (k + 1))) := by
  have hx : xs = xs.take k ++ ([xs[k]'hk] ++ xs.drop (k + 1)) := by
    have h1 : xs.drop k = xs[k]'hk :: xs.drop (k + 1) := List.drop_eq_getElem_cons hk
    calc xs = xs.take k ++ xs.drop k := (List.take_append_drop k xs).symm
      _ = xs.take k ++ (xs[k]'hk :: xs.drop (k + 1)) := by rw [h1]
      _ = _ := by simp
  have hp1 := ptsTo_append (addr := base) (dq := dq)
    (bs1 := xs.take k) (bs2 := [xs[k]'hk] ++ xs.drop (k + 1)) (by simp; omega)
  have hl1 : (xs.take k).length = k := by simp; omega
  rw [hl1] at hp1
  have hp2 := ptsTo_append (addr := base + BitVec.ofNat 64 k) (dq := dq)
    (bs1 := [xs[k]'hk]) (bs2 := xs.drop (k + 1)) (by simp; omega)
  have ha : base + BitVec.ofNat 64 k + BitVec.ofNat 64 [xs[k]'hk].length =
      base + BitVec.ofNat 64 (k + 1) := by
    simp only [List.length_singleton]; bv_omega
  rw [ha] at hp2
  calc ptsTo base dq xs
      = ptsTo base dq (xs.take k ++ ([xs[k]'hk] ++ xs.drop (k + 1))) := by rw [← hx]
    _ = ptsTo base dq (xs.take k) ∗
        ptsTo (base + BitVec.ofNat 64 k) dq ([xs[k]'hk] ++ xs.drop (k + 1)) := hp1
    _ = _ := by rw [hp2]; rfl

/-- Split a `.full` `ptsTo` byte slice around index `k`. -/
theorem ptsTo_split_at_byte (base : BitVec 64) (xs : List (BitVec 8)) (k : Nat)
    (hk : k < xs.length) (h64 : xs.length ≤ 2 ^ 64) :
    ptsTo base .full xs =
      (ptsTo base .full (xs.take k) ∗
       ptsToU8 (base + BitVec.ofNat 64 k) .full (xs[k]'hk) ∗
       ptsTo (base + BitVec.ofNat 64 (k + 1)) .full (xs.drop (k + 1))) :=
  ptsTo_split_at_byte_dq base .full xs k hk h64

/-- Split a 24-byte uninitialized `std::string` slot into 16 + 8 bytes (`str q` + `str x`). -/
theorem uninit24_split_16_8 (p : BitVec 64) :
    ptsToUninit p 24 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8) :=
  ptsToUninit_add (addr := p) (m := 16) (n := 8) (by omega)

/-- Split a 24-byte uninitialized `std::string` slot into three 8-byte header words. -/
theorem uninit24_split_8_8_8 (p : BitVec 64) :
    ptsToUninit p 24 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  have h1 := ptsToUninit_add (addr := p) (m := 8) (n := 16) (by omega)
  have h2 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8) (by omega)
  have h16 : p + 8#64 + 8#64 = p + 16#64 := by bv_omega
  rw [h16] at h2
  rw [h1, h2]

/-- Split a 24-byte uninitialized `std::string` slot into SSO header byte, `n + 1` bytes
    (payload + NUL), and `22 - n` slack bytes. -/
theorem uninit24_split_sso (p : BitVec 64) {n : Nat} (hn : n ≤ 22) :
    ptsToUninit p 24 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) (n + 1) ∗
       ptsToUninit (p + BitVec.ofNat 64 (n + 2)) (22 - n)) := by
  have h1 := ptsToUninit_add (addr := p) (m := 1) (n := 23) (by omega)
  have h2 := ptsToUninit_add (addr := p + 1#64) (m := n + 1) (n := 22 - n) (by omega)
  have h23 : n + 1 + (22 - n) = 23 := by omega
  have haddr : p + 1#64 + BitVec.ofNat 64 (n + 1) = p + BitVec.ofNat 64 (n + 2) := by bv_omega
  rw [h23, haddr] at h2
  rw [h1, h2]

/-- Split a 24-byte uninitialized `std::string` slot into SSO header byte, `n` payload bytes,
    1 NUL byte, and `22 - n` slack bytes. -/
theorem uninit24_split_sso_init (p : BitVec 64) {n : Nat} (hn : n ≤ 22) :
    ptsToUninit p 24 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) n ∗
       ptsToUninit (p + BitVec.ofNat 64 (n + 1)) 1 ∗
       ptsToUninit (p + BitVec.ofNat 64 (n + 2)) (22 - n)) := by
  have hbase := uninit24_split_sso p hn
  have hmid := ptsToUninit_add (addr := p + 1#64) (m := n) (n := 1) (by omega)
  have haddr : p + 1#64 + BitVec.ofNat 64 n = p + BitVec.ofNat 64 (n + 1) := by bv_omega
  rw [haddr] at hmid
  rw [hbase, hmid]
  simp only [sepConj_assoc]

/-- Split a `cap`-byte uninitialized heap buffer into `len + 1` bytes (payload + NUL) and
    `cap - (len + 1)` slack bytes. -/
theorem uninit_cap_split_copy (p : BitVec 64) {len cap : Nat}
    (hle : len + 1 ≤ cap) (h64 : cap ≤ 2 ^ 64) :
    ptsToUninit p cap =
      (ptsToUninit p (len + 1) ∗ ptsToUninit (p + BitVec.ofNat 64 (len + 1)) (cap - (len + 1))) := by
  have h := ptsToUninit_add (addr := p) (m := len + 1) (n := cap - (len + 1)) (by omega)
  rwa [show len + 1 + (cap - (len + 1)) = cap by omega] at h

/-- Split a `cap`-byte uninitialized heap buffer into `len` payload bytes, 1 NUL byte, and
    `cap - (len + 1)` slack bytes. -/
theorem uninit_cap_split_init (p : BitVec 64) {len cap : Nat}
    (hle : len + 1 ≤ cap) (h64 : cap ≤ 2 ^ 64) :
    ptsToUninit p cap =
      (ptsToUninit p len ∗ ptsToUninit (p + BitVec.ofNat 64 len) 1 ∗
       ptsToUninit (p + BitVec.ofNat 64 (len + 1)) (cap - (len + 1))) := by
  have hbase := uninit_cap_split_copy p hle h64
  have hmid := ptsToUninit_add (addr := p) (m := len) (n := 1) (by omega)
  rw [hbase, hmid, sepConj_assoc]

/-! ## 2. SSO Buffer, Word-View, & 16+8 Repack Helpers -/

/-- Join the 23-byte inline SSO payload, NUL byte, and materialized slack under arbitrary `dq`. -/
theorem sso_buf_join_dq (sPtr : BitVec 64) (dq : Dfrac) (bs slack : List (BitVec 8))
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (ptsTo (sPtr + 1#64) dq bs ∗
     ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) dq 0#8 ∗
     ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) dq slack) =
      ptsTo (sPtr + 1#64) dq (bs ++ [0#8] ++ slack) := by
  have ha1 : sPtr + 1#64 + BitVec.ofNat 64 bs.length =
      sPtr + BitVec.ofNat 64 (bs.length + 1) := by bv_omega
  have ha2 : sPtr + 1#64 + BitVec.ofNat 64 (bs ++ [0#8]).length =
      sPtr + BitVec.ofNat 64 (bs.length + 2) := by
    simp only [List.length_append, List.length_singleton]; bv_omega
  have hp1 := ptsTo_append (addr := sPtr + 1#64) (dq := dq)
    (bs1 := bs ++ [0#8]) (bs2 := slack) (by simp [hslack]; omega)
  have hp2 := ptsTo_append (addr := sPtr + 1#64) (dq := dq)
    (bs1 := bs) (bs2 := [0#8]) (by simp; omega)
  rw [hp1, hp2, ha1, ha2]
  change (ptsTo (sPtr + 1#64) dq bs ∗
      ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) dq 0#8 ∗
      ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) dq slack) =
    ((ptsTo (sPtr + 1#64) dq bs ∗
      ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) dq 0#8) ∗
      ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) dq slack)
  sep_perm

/-- Join the 23-byte inline SSO payload, NUL byte, and materialized slack (`.full`). -/
theorem sso_buf_join (sPtr : BitVec 64) (bs slack : List (BitVec 8))
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (ptsTo (sPtr + 1#64) .full bs ∗
     ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
     ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) =
      ptsTo (sPtr + 1#64) .full (bs ++ [0#8] ++ slack) :=
  sso_buf_join_dq sPtr .full bs slack hlen hslack

/-- Split a 23-byte inline SSO buffer (`sPtr + 1`) into 7 bytes + two 8-byte words at `+8` and
    `+16` under arbitrary `dq`. -/
theorem sso_buf_split_words_dq (sPtr : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (hlen : buf.length = 23) :
    ptsTo (sPtr + 1#64) dq buf =
      (ptsTo (sPtr + 1#64) dq (buf.take 7) ∗
       ptsToU64 (sPtr + 8#64) dq (Arm64.word64OfBytesLE buf 7) ∗
       ptsToU64 (sPtr + 16#64) dq (Arm64.word64OfBytesLE buf 15)) := by
  have h1 : buf = buf.take 7 ++ buf.drop 7 := (List.take_append_drop 7 buf).symm
  have h2 : buf.drop 7 = (buf.drop 7).take 8 ++ (buf.drop 7).drop 8 :=
    (List.take_append_drop 8 (buf.drop 7)).symm
  have hd : (buf.drop 7).drop 8 = buf.drop 15 := by rw [List.drop_drop]
  have hw7 : Arm64.leBytes64 (Arm64.word64OfBytesLE buf 7) = (buf.drop 7).take 8 :=
    AtomSep.Pure.leBytes64_word64OfBytesLE (xs := buf) (off := 7) (by omega)
  have hw15 : Arm64.leBytes64 (Arm64.word64OfBytesLE buf 15) = buf.drop 15 := by
    have h := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := buf) (off := 15) (by omega)
    rw [List.take_of_length_le (by simp [hlen])] at h
    exact h
  have hp1 := ptsTo_append (addr := sPtr + 1#64) (dq := dq)
    (bs1 := buf.take 7) (bs2 := buf.drop 7) (by simp [hlen])
  have hl1 : (buf.take 7).length = 7 := by simp [hlen]
  rw [← h1, hl1] at hp1
  have ha8 : sPtr + 1#64 + BitVec.ofNat 64 7 = sPtr + 8#64 := by bv_omega
  rw [ha8] at hp1
  have hp2 := ptsTo_append (addr := sPtr + 8#64) (dq := dq)
    (bs1 := (buf.drop 7).take 8) (bs2 := buf.drop 15) (by simp [hlen])
  have hl2 : ((buf.drop 7).take 8).length = 8 := by simp [hlen]
  rw [← hd, ← h2, hl2] at hp2
  have ha16 : sPtr + 8#64 + BitVec.ofNat 64 8 = sPtr + 16#64 := by bv_omega
  rw [ha16] at hp2
  rw [hp1, hp2]
  unfold ptsToU64
  rw [hw7, hw15, hd]

/-- Split a `.full` 23-byte inline SSO buffer (`sPtr + 1`) into 7 bytes + two 8-byte words at `+8`
    and `+16`. -/
theorem sso_buf_split_words (sPtr : BitVec 64) (buf : List (BitVec 8))
    (hlen : buf.length = 23) :
    ptsTo (sPtr + 1#64) .full buf =
      (ptsTo (sPtr + 1#64) .full (buf.take 7) ∗
       ptsToU64 (sPtr + 8#64) .full (Arm64.word64OfBytesLE buf 7) ∗
       ptsToU64 (sPtr + 16#64) .full (Arm64.word64OfBytesLE buf 15)) :=
  sso_buf_split_words_dq sPtr .full buf hlen

/-- Repack an updated SSO header byte, payload `newBs`, NUL byte, and initialized trailing slack
    into `|==> LibcxxStringSsoAt sPtr newBs`. -/
theorem sso_buf_repack {sPtr : BitVec 64} {newBs rest : List (BitVec 8)}
    (hlen : newBs.length ≤ 22) (hrest : rest.length = 22 - newBs.length) :
    (ptsToU8 sPtr .full (BitVec.ofNat 8 (newBs.length * 2)) ∗
     ptsTo (sPtr + 1#64) .full newBs ∗
     ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 newBs.length) .full 0#8 ∗
     ptsTo (sPtr + 1#64 + BitVec.ofNat 64 (newBs.length + 1)) .full rest) ⊢
      |==> LibcxxStringSsoAt sPtr newBs := by
  have ha1 : sPtr + 1#64 + BitVec.ofNat 64 newBs.length =
      sPtr + BitVec.ofNat 64 (newBs.length + 1) := by bv_omega
  have ha2 : sPtr + 1#64 + BitVec.ofNat 64 (newBs.length + 1) =
      sPtr + BitVec.ofNat 64 (newBs.length + 2) := by bv_omega
  rw [ha1, ha2]
  refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU8 sPtr .full (BitVec.ofNat 8 (newBs.length * 2)) ∗
           ptsTo (sPtr + 1#64) .full newBs ∗
           ptsToU8 (sPtr + BitVec.ofNat 64 (newBs.length + 1)) .full 0#8) ∗
          ptsTo (sPtr + BitVec.ofNat 64 (newBs.length + 2)) .full rest) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _) (ptsTo_uninit_of_full _ rest)) ?_
  rw [hrest]
  refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
  unfold LibcxxStringSsoAt
  exact pure_sepConj_intro_left hlen (by sep_perm)

/-- Reclaim an SSO string with materialized slack bytes back to `|==> ptsToUninit p 24`. -/
theorem sso_buf_to_uninit24 (p : BitVec 64) (bs slack : List (BitVec 8))
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (ptsToU8 p .full (BitVec.ofNat 8 (bs.length * 2)) ∗
     ptsTo (p + 1#64) .full bs ∗
     ptsToU8 (p + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
     ptsTo (p + BitVec.ofNat 64 (bs.length + 2)) .full slack) ⊢
      |==> ptsToUninit p 24 := by
  have hjoin := sso_buf_join p bs slack hlen hslack
  have h1 : (ptsToU8 p .full (BitVec.ofNat 8 (bs.length * 2)) ∗
      ptsTo (p + 1#64) .full (bs ++ [0#8] ++ slack)) =
      ptsTo p .full (BitVec.ofNat 8 (bs.length * 2) :: (bs ++ [0#8] ++ slack)) := by
    have hp := ptsTo_append (addr := p) (dq := .full)
      (bs1 := [BitVec.ofNat 8 (bs.length * 2)]) (bs2 := bs ++ [0#8] ++ slack) (by simp [hslack]; omega)
    simpa [ptsToU8] using hp.symm
  have h24 : (BitVec.ofNat 8 (bs.length * 2) :: (bs ++ [0#8] ++ slack)).length = 24 := by
    simp [hslack]; omega
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsToU8 p .full (BitVec.ofNat 8 (bs.length * 2)) ∗
          (ptsTo (p + 1#64) .full bs ∗
           ptsToU8 (p + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
           ptsTo (p + BitVec.ofNat 64 (bs.length + 2)) .full slack)) ?_
  rw [hjoin, h1]
  have hu := ptsTo_uninit_of_full p (BitVec.ofNat 8 (bs.length * 2) :: (bs ++ [0#8] ++ slack))
  rwa [h24] at hu

/-- Reclaim a word-split SSO object (byte 0 + 7 bytes + two 64-bit words at `+8`/`+16`) back to
    `|==> ptsToUninit p 24`. -/
theorem sso_buf_words_to_uninit24 (p : BitVec 64) (b0 : BitVec 8)
    (pre7 : List (BitVec 8)) (w1 w2 : BitVec 64) (h7 : pre7.length = 7) :
    (ptsToU8 p .full b0 ∗ ptsTo (p + 1#64) .full pre7 ∗
     ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> ptsToUninit p 24 := by
  unfold ptsToU8 ptsToU64
  refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full p [b0])
    (sepConj_mono (ptsTo_uninit_of_full (p + 1#64) pre7)
      (sepConj_mono (ptsTo_uninit_of_full (p + 8#64) (Arm64.leBytes64 w1))
        (ptsTo_uninit_of_full (p + 16#64) (Arm64.leBytes64 w2))))) ?_
  simp only [h7, Arm64.leBytes64, List.length_cons, List.length_nil]
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (bupd_sepConj _ _))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (bupd_sepConj _ _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
  have hs1 : ptsToUninit p 24 = (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 23) :=
    ptsToUninit_add (addr := p) (m := 1) (n := 23) (by omega)
  have hs2 : ptsToUninit (p + 1#64) 23 =
      (ptsToUninit (p + 1#64) 7 ∗ ptsToUninit ((p + 1#64) + 7#64) 16) :=
    ptsToUninit_add (addr := p + 1#64) (m := 7) (n := 16) (by omega)
  have hs3 : ptsToUninit ((p + 1#64) + 7#64) 16 =
      (ptsToUninit ((p + 1#64) + 7#64) 8 ∗ ptsToUninit (((p + 1#64) + 7#64) + 8#64) 8) :=
    ptsToUninit_add (addr := (p + 1#64) + 7#64) (m := 8) (n := 8) (by omega)
  have ha1 : (p + 1#64) + 7#64 = p + 8#64 := by bv_omega
  have ha2 : (p + 8#64) + 8#64 = p + 16#64 := by bv_omega
  rw [hs1, hs2, hs3, ha1, ha2]
  exact Entails.rfl

/-- Assemble an initialized SSO string (with materialized slack) into 16 + 8 bytes for
    128-bit + 64-bit copy/move sequences (`ldr q` + `ldr x`). -/
theorem sso_raw24_split_16_8 (p : BitVec 64) (bs slack : List (BitVec 8))
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    let raw24 := BitVec.ofNat 8 (bs.length * 2) :: bs ++ [0#8] ++ slack
    (ptsToU8 p .full (BitVec.ofNat 8 (bs.length * 2)) ∗
     ptsTo (p + 1#64) .full bs ∗
     ptsToU8 (p + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
     ptsTo (p + BitVec.ofNat 64 (bs.length + 2)) .full slack) =
    (ptsTo p .full (raw24.take 16) ∗ ptsTo (p + 16#64) .full (raw24.drop 16)) := by
  dsimp only
  have hjoin := sso_buf_join p bs slack hlen hslack
  have h1 : (ptsToU8 p .full (BitVec.ofNat 8 (bs.length * 2)) ∗
      ptsTo (p + 1#64) .full (bs ++ [0#8] ++ slack)) =
      ptsTo p .full (BitVec.ofNat 8 (bs.length * 2) :: (bs ++ [0#8] ++ slack)) := by
    have hp := ptsTo_append (addr := p) (dq := .full)
      (bs1 := [BitVec.ofNat 8 (bs.length * 2)]) (bs2 := bs ++ [0#8] ++ slack)
      (by simp [hslack]; omega)
    simpa [ptsToU8] using hp.symm
  have hsp := ptsTo_append (addr := p) (dq := .full)
    (bs1 := (BitVec.ofNat 8 (bs.length * 2) :: (bs ++ [0#8] ++ slack)).take 16)
    (bs2 := (BitVec.ofNat 8 (bs.length * 2) :: (bs ++ [0#8] ++ slack)).drop 16)
    (by simp [hslack]; omega)
  have htl : ((BitVec.ofNat 8 (bs.length * 2) :: (bs ++ [0#8] ++ slack)).take 16).length = 16 := by
    simp [hslack]; omega
  rw [List.take_append_drop, htl] at hsp
  have hcons : BitVec.ofNat 8 (bs.length * 2) :: bs ++ [0#8] ++ slack =
      BitVec.ofNat 8 (bs.length * 2) :: (bs ++ [0#8] ++ slack) := by simp [List.cons_append]
  rw [hcons]
  calc (ptsToU8 p .full (BitVec.ofNat 8 (bs.length * 2)) ∗
        ptsTo (p + 1#64) .full bs ∗
        ptsToU8 (p + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
        ptsTo (p + BitVec.ofNat 64 (bs.length + 2)) .full slack)
      = ptsToU8 p .full (BitVec.ofNat 8 (bs.length * 2)) ∗
        (ptsTo (p + 1#64) .full bs ∗
         ptsToU8 (p + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
         ptsTo (p + BitVec.ofNat 64 (bs.length + 2)) .full slack) := by sep_perm
    _ = ptsToU8 p .full (BitVec.ofNat 8 (bs.length * 2)) ∗
        ptsTo (p + 1#64) .full (bs ++ [0#8] ++ slack) := by rw [hjoin]
    _ = ptsTo p .full (BitVec.ofNat 8 (bs.length * 2) :: (bs ++ [0#8] ++ slack)) := h1
    _ = _ := hsp

/-- Repack 16 + 8 raw SSO bytes back into `|==> LibcxxStringAt block p bs`. -/
theorem sso_raw16_8_to_stringAt (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (bs slack : List (BitVec 8))
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    let raw24 := BitVec.ofNat 8 (bs.length * 2) :: bs ++ [0#8] ++ slack
    (ptsTo p .full (raw24.take 16) ∗ ptsTo (p + 16#64) .full (raw24.drop 16)) ⊢
      |==> LibcxxStringAt block p bs := by
  dsimp only
  rw [← sso_raw24_split_16_8 p bs slack hlen hslack]
  have ha1 : p + BitVec.ofNat 64 (bs.length + 1) = p + 1#64 + BitVec.ofNat 64 bs.length := by bv_omega
  have ha2 : p + BitVec.ofNat 64 (bs.length + 2) = p + 1#64 + BitVec.ofNat 64 (bs.length + 1) := by bv_omega
  rw [ha1, ha2]
  exact Entails.trans (sso_buf_repack hlen hslack) (bupd_mono (libcxxStringAt_of_sso block p bs))

/-- Reclaim 16 + 8 initialized bytes back into `|==> ptsToUninit p 24`. -/
theorem raw16_8_to_uninit24 (p : BitVec 64) (b16 b8 : List (BitVec 8))
    (h16 : b16.length = 16) (h8 : b8.length = 8) :
    (ptsTo p .full b16 ∗ ptsTo (p + 16#64) .full b8) ⊢ |==> ptsToUninit p 24 := by
  have hp := ptsTo_append (addr := p) (dq := .full) (bs1 := b16) (bs2 := b8) (by omega)
  rw [h16] at hp
  rw [← hp]
  have hu := ptsTo_uninit_of_full p (b16 ++ b8)
  have hlen : (b16 ++ b8).length = 24 := by simp [h16, h8]
  rwa [hlen] at hu

/-! ## 3. Long-Mode Unpack / Pack, Append Framing, Repack, & Teardown -/

/-- Unpack a framed `LibcxxStringLongAt` into its pure invariants, 3 header words,
    NUL-terminated payload, uninitialized tail slack, allocator block, and frame `R`. -/
theorem unpack_libcppStringLong (block : BitVec 64 → Nat → SepProp)
    (sPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) (dataPtr : BitVec 64) (R : SepProp) :
    (LibcxxStringLongAt block sPtr bs cap dataPtr ∗ R) ⊢
      ⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧ dataPtr ≠ 0#64 ∧
        dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
      ptsToU64 sPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
      ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (sPtr + 16#64) .full dataPtr ∗
      ptsTo dataPtr .full (bs ++ [0#8]) ∗
      ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
      block dataPtr cap ∗ R := by
  unfold LibcxxStringLongAt
  sep_perm

/-- Unpack an existentially-quantified `LibcxxStringLongAt` framed with `R`. -/
theorem unpack_libcppStringLong_exists (block : BitVec 64 → Nat → SepProp)
    (sPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) (R : SepProp) :
    ((∃ₛ dataPtr : BitVec 64, LibcxxStringLongAt block sPtr bs cap dataPtr) ∗ R) ⊢
      ∃ₛ dataPtr : BitVec 64,
        ⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧ dataPtr ≠ 0#64 ∧
          dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
        ptsToU64 sPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
        ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (sPtr + 16#64) .full dataPtr ∗
        ptsTo dataPtr .full (bs ++ [0#8]) ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
        block dataPtr cap ∗ R := by
  rw [sepExists_sepConj_left]
  exact sepExists_mono fun dataPtr => unpack_libcppStringLong block sPtr bs cap dataPtr R

/-- Pack the 3 header words, NUL-terminated payload, tail slack, and allocator block into
    `LibcxxStringLongAt`. -/
theorem pack_libcppStringLong (block : BitVec 64 → Nat → SepProp)
    (sPtr dataPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hpure : cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧ dataPtr ≠ 0#64 ∧
      dataPtr.toNat + cap ≤ USER_VA_LIMIT) :
    (ptsToU64 sPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
     ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
     ptsToU64 (sPtr + 16#64) .full dataPtr ∗
     ptsTo dataPtr .full (bs ++ [0#8]) ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
     block dataPtr cap) ⊢
      LibcxxStringLongAt block sPtr bs cap dataPtr := by
  unfold LibcxxStringLongAt
  exact pure_sepConj_intro_left hpure Entails.rfl

/-- Prepare a long-string heap buffer for appending `addLen` bytes plus a new trailing NUL byte
    (`bs.length + addLen + 1 ≤ cap`). -/
theorem prepare_string_buf_append (bufPtr : BitVec 64) (bs : List (BitVec 8)) (cap addLen : Nat)
    (hfit : bs.length + addLen + 1 ≤ cap) (_hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsTo bufPtr .full (bs ++ [0#8]) ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
      |==>
        (ptsTo bufPtr .full bs ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) addLen ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + addLen)) 1 ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + addLen + 1))
           (cap - (bs.length + addLen + 1))) := by
  rw [ptsTo_append (by simp; omega)]
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsTo bufPtr .full bs ∗
          (ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full [0#8] ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl
    (sepConj_mono (ptsTo_uninit_of_full (bufPtr + BitVec.ofNat 64 bs.length) [0#8]) Entails.rfl)) ?_
  simp only [List.length_singleton]
  refine Entails.trans (sepConj_mono Entails.rfl (bupd_frame_r _ _)) ?_
  refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
  rw [show (ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) =
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) by
        have h := ptsToUninit_add (addr := bufPtr + BitVec.ofNat 64 bs.length)
          (m := 1) (n := cap - (bs.length + 1)) (by omega)
        rw [show 1 + (cap - (bs.length + 1)) = cap - bs.length by omega, bv64_add_ofNat_add] at h
        exact h.symm,
      show ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) =
        (ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) addLen ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + addLen)) 1 ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + addLen + 1))
           (cap - (bs.length + addLen + 1))) by
        conv => lhs; rw [show cap - bs.length = addLen + (1 + (cap - (bs.length + addLen + 1))) by omega]
        rw [ptsToUninit_add (by omega), bv64_add_ofNat_add, ptsToUninit_add (by omega),
          bv64_add_ofNat_add]]
  exact Entails.rfl

/-- Join original bytes `bs`, appended bytes `addBs`, and trailing NUL byte back into a single
    `ptsTo bufPtr .full ((bs ++ addBs) ++ [0#8])`. -/
theorem finish_string_buf_append (bufPtr : BitVec 64) (bs addBs : List (BitVec 8))
    (_hlen : addBs.length < 2 ^ 63) (hbnd : bufPtr.toNat + bs.length + addBs.length + 1 ≤ 2 ^ 64) :
    (ptsTo bufPtr .full bs ∗
     ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full addBs ∗
     ptsTo (bufPtr + BitVec.ofNat 64 (bs.length + addBs.length)) .full [0#8]) =
    ptsTo bufPtr .full ((bs ++ addBs) ++ [0#8]) := by
  have h2 := ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := bs ++ addBs) (bs2 := [0#8])
    (by simp; omega)
  rw [List.length_append] at h2
  rw [← sepConj_assoc,
    (ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := bs) (bs2 := addBs) (by omega)).symm, ← h2]

/-- Prepare a `LibcxxStringLongAt` directly for an in-capacity append of `addLen` bytes. -/
theorem libcxxStringLongAt_prepare_append {block : BitVec 64 → Nat → SepProp}
    {sPtr dataPtr : BitVec 64} {bs : List (BitVec 8)} {cap addLen : Nat}
    (hfit : bs.length + addLen < cap) :
    LibcxxStringLongAt block sPtr bs cap dataPtr ⊢
      |==>
        (⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length + addLen < cap ∧ dataPtr ≠ 0#64 ∧
          dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
         ptsToU64 sPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
         ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
         ptsToU64 (sPtr + 16#64) .full dataPtr ∗
         ptsTo dataPtr .full bs ∗
         ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) addLen ∗
         ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + addLen)) 1 ∗
         ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + addLen + 1))
           (cap - (bs.length + addLen + 1)) ∗
         block dataPtr cap) := by
  unfold LibcxxStringLongAt
  refine pure_sepConj_elim_left fun ⟨heven, hcap, _hlen, hne, hva⟩ => ?_
  have hbnd : dataPtr.toNat + cap ≤ 2 ^ 64 := by unfold USER_VA_LIMIT at hva; omega
  have hprep := prepare_string_buf_append dataPtr bs cap addLen (by omega) hbnd
  refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo dataPtr .full (bs ++ [0#8]) ∗
           ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ∗
          (ptsToU64 sPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
           ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
           ptsToU64 (sPtr + 16#64) .full dataPtr ∗
           block dataPtr cap)) ?_
  refine Entails.trans (sepConj_mono hprep Entails.rfl) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  exact pure_sepConj_intro_left ⟨heven, hcap, hfit, hne, hva⟩ (by sep_perm)

/-- Repack a `LibcxxStringLongAt` after writing `addBs`, trailing NUL, and updated length. -/
theorem libcxxStringLongAt_finish_append {block : BitVec 64 → Nat → SepProp}
    {sPtr dataPtr : BitVec 64} {bs addBs : List (BitVec 8)} {cap : Nat}
    (heven : cap % 2 = 0) (hcap : 24 ≤ cap) (hfit : bs.length + addBs.length < cap)
    (hne : dataPtr ≠ 0#64) (hva : dataPtr.toNat + cap ≤ USER_VA_LIMIT) :
    (ptsToU64 sPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
     ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 (bs.length + addBs.length)) ∗
     ptsToU64 (sPtr + 16#64) .full dataPtr ∗
     ptsTo dataPtr .full bs ∗
     ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full addBs ∗
     ptsToU8 (dataPtr + BitVec.ofNat 64 (bs.length + addBs.length)) .full 0#8 ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + addBs.length + 1))
       (cap - (bs.length + addBs.length + 1)) ∗
     block dataPtr cap) ⊢
      LibcxxStringLongAt block sPtr (bs ++ addBs) cap dataPtr := by
  have hva64 : dataPtr.toNat + cap ≤ 2 ^ 64 := by unfold USER_VA_LIMIT at hva; omega
  have hadd63 : addBs.length < 2 ^ 63 := by unfold USER_VA_LIMIT at hva; omega
  have hjoin := finish_string_buf_append dataPtr bs addBs hadd63 (by omega)
  unfold LibcxxStringLongAt
  refine pure_sepConj_intro_left ⟨heven, hcap, by simp; omega, hne, hva⟩ ?_
  simp only [List.length_append]
  rw [← hjoin]
  unfold ptsToU8
  sep_perm

/-- Repack a truncated/shrunk Long string buffer (releasing old initialized tail `rest` back
    into `ptsToUninit`) into `|==> LibcxxStringLongAt block sPtr newBs cap dataPtr`. -/
theorem long_buf_repack {block : BitVec 64 → Nat → SepProp}
    {sPtr dataPtr : BitVec 64} {newBs rest : List (BitVec 8)} {oldLen cap : Nat}
    (heven : cap % 2 = 0) (hcap : 24 ≤ cap) (hlen : newBs.length ≤ oldLen)
    (hold : oldLen < cap) (hne : dataPtr ≠ 0#64)
    (hva : dataPtr.toNat + cap ≤ USER_VA_LIMIT)
    (hrest : rest.length = oldLen - newBs.length) :
    (ptsToU64 sPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
     ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 newBs.length) ∗
     ptsToU64 (sPtr + 16#64) .full dataPtr ∗
     ptsTo dataPtr .full newBs ∗
     ptsToU8 (dataPtr + BitVec.ofNat 64 newBs.length) .full 0#8 ∗
     ptsTo (dataPtr + BitVec.ofNat 64 (newBs.length + 1)) .full rest ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (oldLen + 1)) (cap - (oldLen + 1)) ∗
     block dataPtr cap) ⊢
      |==> LibcxxStringLongAt block sPtr newBs cap dataPtr := by
  have hcap64 : cap < 2 ^ 64 := by unfold USER_VA_LIMIT at hva; omega
  have hjoin : ptsTo dataPtr .full newBs ∗
      ptsToU8 (dataPtr + BitVec.ofNat 64 newBs.length) .full 0#8 =
      ptsTo dataPtr .full (newBs ++ [0#8]) := by
    rw [ptsTo_append (by simp; omega)]; rfl
  have hmerge : (ptsTo (dataPtr + BitVec.ofNat 64 (newBs.length + 1)) .full rest ∗
      ptsToUninit (dataPtr + BitVec.ofNat 64 (oldLen + 1)) (cap - (oldLen + 1))) ⊢
      |==> ptsToUninit (dataPtr + BitVec.ofNat 64 (newBs.length + 1)) (cap - (newBs.length + 1)) := by
    refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ rest) (Entails.refl _)) ?_
    rw [hrest]
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    have ha : dataPtr + BitVec.ofNat 64 (newBs.length + 1) +
        BitVec.ofNat 64 (oldLen - newBs.length) =
        dataPtr + BitVec.ofNat 64 (oldLen + 1) := by bv_omega
    rw [← ha, ← ptsToUninit_add (by omega)]
    have hsum : oldLen - newBs.length + (cap - (oldLen + 1)) = cap - (newBs.length + 1) := by omega
    rw [hsum]
    exact Entails.refl _
  refine Entails.trans (by
    rw [← hjoin]
    sep_perm :
      _ ⊢ (ptsTo (dataPtr + BitVec.ofNat 64 (newBs.length + 1)) .full rest ∗
           ptsToUninit (dataPtr + BitVec.ofNat 64 (oldLen + 1)) (cap - (oldLen + 1))) ∗
          (ptsToU64 sPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
           ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 newBs.length) ∗
           ptsToU64 (sPtr + 16#64) .full dataPtr ∗
           ptsTo dataPtr .full (newBs ++ [0#8]) ∗
           block dataPtr cap)) ?_
  refine Entails.trans (sepConj_mono hmerge (Entails.refl _)) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  unfold LibcxxStringLongAt
  exact pure_sepConj_intro_left ⟨heven, hcap, by omega, hne, hva⟩ (by sep_perm)

/-- Reclaim a long-mode heap buffer (`bs ++ [0#8]` + uninitialized tail) into
    `|==> ptsToUninit dataPtr cap` for `operator delete`. -/
theorem long_buf_to_uninit (dataPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hlt : bs.length < cap) (hcap64 : cap ≤ 2 ^ 64) :
    (ptsTo dataPtr .full (bs ++ [0#8]) ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
      |==> ptsToUninit dataPtr cap := by
  refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full dataPtr (bs ++ [0#8])) Entails.rfl) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  have hlen : (bs ++ [0#8]).length = bs.length + 1 := by simp
  have hsum : bs.length + 1 + (cap - (bs.length + 1)) = cap := by omega
  rw [hlen, ← ptsToUninit_add (by omega), hsum]
  exact Entails.rfl

/-- Reclaim a split long-mode heap buffer (payload `bs`, separate NUL byte, and uninitialized
    tail) into `|==> ptsToUninit dataPtr cap` for `operator delete`. -/
theorem long_buf_parts_to_uninit (dataPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hlt : bs.length < cap) (hcap64 : cap ≤ 2 ^ 64) :
    (ptsTo dataPtr .full bs ∗
     ptsToU8 (dataPtr + BitVec.ofNat 64 bs.length) .full 0#8 ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
      |==> ptsToUninit dataPtr cap := by
  have hjoin : (ptsTo dataPtr .full bs ∗ ptsToU8 (dataPtr + BitVec.ofNat 64 bs.length) .full 0#8) =
      ptsTo dataPtr .full (bs ++ [0#8]) := by
    rw [ptsTo_append (by simp; omega)]; rfl
  refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo dataPtr .full bs ∗ ptsToU8 (dataPtr + BitVec.ofNat 64 bs.length) .full 0#8) ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ?_
  rw [hjoin]
  exact long_buf_to_uninit dataPtr bs cap hlt hcap64

/-- Join the first two 8-byte words of a long-mode header into a 16-byte chunk alongside word 2
    for 128-bit + 64-bit copy/move sequences (`ldr q` + `ldr x`). -/
theorem long_hdr_join_16_8 (p capWord lenWord dataPtr : BitVec 64) :
    (ptsToU64 p .full capWord ∗ ptsToU64 (p + 8#64) .full lenWord ∗ ptsToU64 (p + 16#64) .full dataPtr) =
    (ptsTo p .full (Arm64.leBytes64 capWord ++ Arm64.leBytes64 lenWord) ∗
     ptsTo (p + 16#64) .full (Arm64.leBytes64 dataPtr)) := by
  have h8 : (Arm64.leBytes64 capWord).length = 8 := by simp [Arm64.leBytes64]
  have hp := ptsTo_append (addr := p) (dq := .full)
    (bs1 := Arm64.leBytes64 capWord) (bs2 := Arm64.leBytes64 lenWord) (by simp [Arm64.leBytes64])
  rw [h8] at hp
  unfold ptsToU64
  calc (ptsTo p .full (Arm64.leBytes64 capWord) ∗
        ptsTo (p + 8#64) .full (Arm64.leBytes64 lenWord) ∗
        ptsTo (p + 16#64) .full (Arm64.leBytes64 dataPtr))
      = (ptsTo p .full (Arm64.leBytes64 capWord) ∗
         ptsTo (p + 8#64) .full (Arm64.leBytes64 lenWord)) ∗
        ptsTo (p + 16#64) .full (Arm64.leBytes64 dataPtr) := by sep_perm
    _ = _ := by rw [← hp]

/-- Reclaim three consecutive 64-bit header words into `|==> ptsToUninit p 24`. -/
theorem long_hdr_to_uninit24 (p w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> ptsToUninit p 24 := by
  rw [long_hdr_join_16_8]
  exact raw16_8_to_uninit24 p _ _ (by simp [Arm64.leBytes64]) (by simp [Arm64.leBytes64])

end VerifiedLibraries.Libcxx
