/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.StatesDefs

/-!
# SPQR v1.6.0 `send_ek` Chunked Receive Shared Budgets & Spatial Helpers (`ChunkedRecvEkBase`)

Shared resource budget definitions, pure state-machine unpackers, 16-bucket empty `PolyDecoder`
spatial builders, NEON byte-splitting lemmas, and `PolyEncoder` tag/drop helpers for
`ChunkedRecvEkSimple` and `ChunkedRecvEkCt2` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails MachineRegs AbiSpec AbiCallOk SepPersistent pers_dup
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch Chunk Point Poly SortedSetPt PolyEncoder PolyDecoder MlKem
  spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Chunked.SendEk (HeaderSentRecvChunk)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrFlatVecOwn SpqrByteVecOwn SpqrOptByteVecOwn AuthenticatorOwn
  PointSliceOwn PolySliceOwn SortedSetPtOwn SortedSetSliceOwn
  PolyEncoderOwn PolyDecoderOwn ptListLeBytes
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound
  relocatable_spqrByteVecOwn relocatable_authenticatorOwn
  ptsToUninit_split2
)
open LibsignalBinary.Proofs.Spqr.PolyBase (PolyDecoderWf)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  polyEncoder_word0_ne_two except_bind_ok
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)

/-! ## 1. Budget Functions & Prefix Maximum -/

/-- Prefix maximum `max_{0 ≤ i ≤ n} f i` used to bound `encodeBytesPhysNeed ek.length` (`n = 1048576`)
and `reallocPhysCost newCap` (`n = 2174`) uniformly without unfolding large constants in kernel. -/
@[expose] def maxUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n + 1 => Nat.max (maxUpTo f n) (f (n + 1))

theorem le_maxUpTo (f : Nat → Nat) {k n : Nat} (hk : k ≤ n) : f k ≤ maxUpTo f n := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    exact Nat.le_refl _
  | succ m ih =>
    by_cases hkm : k ≤ m
    · exact Nat.le_trans (ih hkm) (Nat.le_max_left _ _)
    · have hkeq : k = m + 1 := by omega
      subst hkeq
      exact Nat.le_max_right _ _

/-! ## 2. Empty `PolyDecoder` & Pure Transition Unpackers -/

/-- Fresh empty 16-bucket `PolyDecoder` constructed inline by Rust (`PolyDecoder::new(2 * pts)`). -/
@[expose] def emptyPolyDecoder (ptsNeeded : Nat) : PolyDecoder :=
  { ptsNeeded := ptsNeeded
    pts := List.replicate 16 SortedSetPt.new
    isComplete := false }

theorem emptyPolyDecoder_wf (ptsNeeded : Nat) : PolyDecoderWf (emptyPolyDecoder ptsNeeded) := by
  intro s hs
  rw [emptyPolyDecoder, List.mem_replicate] at hs
  rcases hs with ⟨_, rfl⟩
  exact List.Pairwise.nil

theorem mapError_eq_ok {ε ε' α : Type} {f : ε → ε'} {r : Except ε α} {v : α} :
    r.mapError f = .ok v ↔ r = .ok v := by
  cases r <;> simp [Except.mapError]

theorem liftSpqrPanic_eq_ok {α : Type}
    {r : Except CryptoVerification.LibsignalSpqrV1.SpqrPanic α} {v : α} :
    CryptoVerification.LibsignalSpqrV1.liftSpqrPanic r = .ok v ↔ r = .ok v := by
  cases r <;> simp [CryptoVerification.LibsignalSpqrV1.liftSpqrPanic]

theorem encodeBytes_ok_len_le {msg : List (BitVec 8)} {enc : PolyEncoder}
    (h : PolyEncoder.encodeBytes msg = .ok (.ok enc)) :
    msg.length ≤ 1048576 := by
  unfold PolyEncoder.encodeBytes PolyEncoder.encodeBytesBase at h
  by_cases hodd : (msg.length % 2 != 0) = true
  · simp [hodd, Pure.pure, Except.pure] at h
  · by_cases hgt : 65536 * CryptoVerification.LibsignalSpqrV1.NUM_POLYS < msg.length
    · simp [hodd, hgt, Pure.pure, Except.pure] at h
    · change ¬ (1048576 < msg.length) at hgt
      omega

theorem unpack_keysSampled_ok {F : ShaCompress}
    {self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F)}
    {epoch : Epoch} {chunk : Chunk}
    {res : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F)}
    (hok : self.recv_ct1_chunk epoch chunk = .ok res) :
    epoch = self.uc.epoch ∧
    ∃ (dec1 : PolyDecoder) (sendingEk : PolyEncoder),
      (emptyPolyDecoder 480).addChunk chunk = .ok dec1 ∧
      PolyEncoder.encodeBytes self.uc.ek = .ok (.ok sendingEk) ∧
      self.uc.ek.length ≤ 1048576 ∧
      res = { uc := { epoch := self.uc.epoch, auth := self.uc.auth, dk := self.uc.dk }
              sending_ek := sendingEk
              receiving_ct1 := dec1 } := by
  rcases self with ⟨⟨epSelf, authSelf, ekSelf, dkSelf⟩, sendingHdrSelf⟩
  dsimp only [spqrPolyApi, spqrAuthApi] at *
  unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.recv_ct1_chunk at hok
  by_cases hne : (epoch != epSelf) = true
  · simp [hne] at hok
  · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hok
    have hep : epoch = epSelf := by simpa [bne_iff_ne] using hne
    rcases except_bind_ok hok with ⟨dec0, hdec0, h1⟩
    have hdec0_eq : dec0 = emptyPolyDecoder 480 := by
      unfold CryptoVerification.LibsignalSpqrV1.expectDecoderNew at hdec0
      dsimp only [Bind.bind, Except.bind, MonadLift.monadLift,
        CryptoVerification.LibsignalSpqrV1.liftSpqrPanic,
        PolyDecoder.new, PolyDecoder.newWithPolyCount,
        CryptoVerification.LibsignalSpqrV1.CIPHERTEXT1_SIZE] at hdec0
      injection hdec0 with h; exact h.symm
    subst hdec0_eq
    rcases except_bind_ok h1 with ⟨dec1, hadd, h2⟩
    change CryptoVerification.LibsignalSpqrV1.liftSpqrPanic
      (((emptyPolyDecoder 480).addChunk chunk).mapError _) = .ok dec1 at hadd
    rw [liftSpqrPanic_eq_ok, mapError_eq_ok] at hadd
    dsimp only [CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.send_ek] at h2
    rcases except_bind_ok h2 with ⟨sendingEk, hencExp, hret⟩
    have henc : PolyEncoder.encodeBytes ekSelf = .ok (.ok sendingEk) := by
      unfold CryptoVerification.LibsignalSpqrV1.expectEncodeBytes at hencExp
      rcases except_bind_ok hencExp with ⟨r, hr, hmatch⟩
      change CryptoVerification.LibsignalSpqrV1.liftSpqrPanic
        ((PolyEncoder.encodeBytes ekSelf).mapError _) = .ok r at hr
      rw [liftSpqrPanic_eq_ok, mapError_eq_ok] at hr
      cases r with
      | error e => cases hmatch
      | ok enc => injection hmatch with heq; subst heq; exact hr
    injection hret with hres
    exact ⟨hep, dec1, sendingEk, hadd, henc, encodeBytes_ok_len_le henc, hres.symm⟩

theorem unpack_hdrSent_ok {F : ShaCompress}
    {self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F)}
    {epoch : Epoch} {chunk : Chunk}
    {res : HeaderSentRecvChunk spqrPolyApi (spqrAuthApi F)}
    (hok : self.recv_ct1_chunk epoch chunk = .ok res) :
    epoch = self.uc.epoch ∧
    ∃ (dec1 : PolyDecoder) (optMsg : Option (List (BitVec 8))),
      self.receiving_ct1.addChunk chunk = .ok dec1 ∧
      dec1.decodedMessage = .ok optMsg ∧
      match optMsg with
      | none =>
        res = .stillReceiving { uc := self.uc, sending_ek := self.sending_ek, receiving_ct1 := dec1 }
      | some ct1 =>
        res = .done { uc := { epoch := self.uc.epoch, auth := self.uc.auth, dk := self.uc.dk, ct1 := ct1 }
                      sending_ek := self.sending_ek } := by
  unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.recv_ct1_chunk at hok
  by_cases hne : (epoch != self.uc.epoch) = true
  · simp [hne] at hok
  · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hok
    have hep : epoch = self.uc.epoch := by simpa [bne_iff_ne] using hne
    rcases except_bind_ok hok with ⟨dec1, hadd, h1⟩
    dsimp only [spqrPolyApi, spqrAuthApi] at dec1 hadd h1 ⊢
    change CryptoVerification.LibsignalSpqrV1.liftSpqrPanic
      ((PolyDecoder.addChunk self.receiving_ct1 chunk).mapError _) = .ok dec1 at hadd
    rw [liftSpqrPanic_eq_ok, mapError_eq_ok] at hadd
    rcases except_bind_ok h1 with ⟨optMsg, hmsg, h2⟩
    change CryptoVerification.LibsignalSpqrV1.liftSpqrPanic
      ((dec1.decodedMessage).mapError _) = .ok optMsg at hmsg
    rw [liftSpqrPanic_eq_ok, mapError_eq_ok] at hmsg
    refine ⟨hep, dec1, optMsg, hadd, hmsg, ?_⟩
    cases optMsg with
    | none => injection h2 with hres; exact hres.symm
    | some ct1 =>
      dsimp only at h2
      rcases except_bind_ok h2 with ⟨uc', huc', hret⟩
      unfold CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.recv_ct1 at huc'
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at huc'
      injection huc' with huc_eq; subst huc_eq
      injection hret with hres; exact hres.symm

theorem unpack_ct1Recv_ok {F : ShaCompress}
    {self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F)}
    {epoch : Epoch} {chunk : Chunk}
    {res : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F)}
    (hok : self.recv_ct2_chunk epoch chunk = .ok res) :
    epoch = self.uc.epoch ∧
    ∃ dec1 : PolyDecoder,
      (emptyPolyDecoder 80).addChunk chunk = .ok dec1 ∧
      res = { uc := self.uc, receiving_ct2 := dec1 } := by
  unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.recv_ct2_chunk at hok
  by_cases hne : (epoch != self.uc.epoch) = true
  · simp [hne] at hok
  · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hok
    have hep : epoch = self.uc.epoch := by simpa [bne_iff_ne] using hne
    rcases except_bind_ok hok with ⟨dec0, hdec0, hrest⟩
    have hdec0_eq : dec0 = emptyPolyDecoder 80 := by
      unfold CryptoVerification.LibsignalSpqrV1.expectDecoderNew spqrPolyApi at hdec0
      dsimp only [Bind.bind, Except.bind, MonadLift.monadLift,
        CryptoVerification.LibsignalSpqrV1.liftSpqrPanic,
        PolyDecoder.new, PolyDecoder.newWithPolyCount,
        CryptoVerification.LibsignalSpqrV1.CIPHERTEXT2_SIZE,
        CryptoVerification.LibsignalSpqrV1.AUTHENTICATOR_MACSIZE] at hdec0
      injection hdec0 with h; exact h.symm
    subst hdec0_eq
    rcases except_bind_ok hrest with ⟨dec1, hadd, hret⟩
    dsimp only [spqrPolyApi, spqrAuthApi] at dec1 hadd hret ⊢
    change CryptoVerification.LibsignalSpqrV1.liftSpqrPanic
      (((emptyPolyDecoder 80).addChunk chunk).mapError _) = .ok dec1 at hadd
    rw [liftSpqrPanic_eq_ok, mapError_eq_ok] at hadd
    injection hret with hres
    exact ⟨hep, dec1, hadd, hres.symm⟩

/-! ## 3. Stack, Register Immediate, & `Reaches` Framing Helpers -/

theorem movw_1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
theorem movw_2 : BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = 2#64 := rfl
theorem movw_3 : BitVec.zeroExtend 64 (BitVec.truncate 32 3#64) = 3#64 := rfl
theorem movw_8 : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 := rfl
theorem movw_32 : BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 := rfl
theorem movw_33 : BitVec.zeroExtend 64 (BitVec.truncate 32 33#64) = 33#64 := rfl
theorem movw_35 : BitVec.zeroExtend 64 (BitVec.truncate 32 35#64) = 35#64 := rfl
theorem movw_80 : BitVec.zeroExtend 64 (BitVec.truncate 32 80#64) = 80#64 := rfl
theorem movw_128 : BitVec.zeroExtend 64 (BitVec.truncate 32 128#64) = 128#64 := rfl
theorem movw_400 : BitVec.zeroExtend 64 (BitVec.truncate 32 400#64) = 400#64 := rfl
theorem movw_960 : BitVec.zeroExtend 64 (BitVec.truncate 32 960#64) = 960#64 := rfl

theorem readSlice_leBytes128_pair (a b : BitVec 128) :
    AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32 = leBytes128 a ++ leBytes128 b := by
  simp [AtomSep.Pure.readSlice]

theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post := by
  refine Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

theorem reaches_materialize_3rd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B rest : SepProp} (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hk : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches onExit pc (A ∗ B ∗ ptsTo addr .full bs ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ ptsToUninit addr len ∗ rest) post := by
  refine Reaches.mono_pre (by sep_perm :
    (A ∗ B ∗ ptsToUninit addr len ∗ rest) ⊢ (ptsToUninit addr len ∗ (A ∗ B ∗ rest))) ?_
  refine AtomSep.Reaches.materialize_uninit addr len fun bs hbs => ?_
  exact Reaches.mono_pre (by sep_perm :
    (ptsTo addr .full bs ∗ (A ∗ B ∗ rest)) ⊢ (A ∗ B ∗ ptsTo addr .full bs ∗ rest)) (hk bs hbs)

theorem sp_sub_toNat {sp : BitVec 64} {frame : Nat}
    (hframe : frame ≤ sp.toNat) (h64 : frame < 2 ^ 64) :
    (sp - BitVec.ofNat 64 frame).toNat = sp.toNat - frame := by
  have hmod : (BitVec.ofNat 64 frame).toNat = frame := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hmod]; exact hframe), hmod]

theorem sp_sub_add_bnd_al8 {sp : BitVec 64} {frame off sz : Nat}
    (hsp16 : sp.toNat % 16 = 0) (hframe : frame ≤ sp.toNat)
    (hhi : off + sz ≤ frame) (hf8 : frame % 8 = 0) (ho8 : off % 8 = 0) (h64 : frame < 2 ^ 64) :
    ((sp - BitVec.ofNat 64 frame) + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 ∧
      ((sp - BitVec.ofNat 64 frame) + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have hlt := sp.isLt
  have hsub := sp_sub_toNat hframe h64
  have hoff : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hadd : ((sp - BitVec.ofNat 64 frame) + BitVec.ofNat 64 off).toNat =
      sp.toNat - frame + off := by
    rw [BitVec.toNat_add, hsub, hoff, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega⟩

theorem sp_sub_bnd_al8 {sp : BitVec 64} {frame sz : Nat}
    (hsp16 : sp.toNat % 16 = 0) (hframe : frame ≤ sp.toNat)
    (hhi : sz ≤ frame) (hf8 : frame % 8 = 0) (h64 : frame < 2 ^ 64) :
    (sp - BitVec.ofNat 64 frame).toNat + sz ≤ 2 ^ 64 ∧
      (sp - BitVec.ofNat 64 frame).toNat % 8 = 0 := by
  have hlt := sp.isLt
  have hsub := sp_sub_toNat hframe h64
  exact ⟨by omega, by omega⟩

theorem memcpy_pure (bs : List (BitVec 8)) (dst src szBv : BitVec 64) (sz : Nat)
    (hsz : szBv.toNat = sz) (hlen : bs.length = sz)
    (hdst : dst.toNat + sz ≤ 2 ^ 64) (hsrc : src.toNat + sz ≤ 2 ^ 64) :
    bs.length = szBv.toNat ∧ dst.toNat + szBv.toNat ≤ 2 ^ 64 ∧ src.toNat + szBv.toNat ≤ 2 ^ 64 := by
  rw [hsz]; exact ⟨hlen, hdst, hsrc⟩

/-! ## 4. Pre-Split 393-Byte Uninit Slots & Empty `PolyDecoder` Assembly -/

private theorem ptsToUninit_48_slots (p : BitVec 64) :
    ptsToUninit p 48 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 0x10#64) 16 ∗ ptsToUninit (p + 0x20#64) 16) := by
  rw [ptsToUninit_split2 p 16 32 (by decide),
      ptsToUninit_split2 (p + 0x10#64) 16 16 (by decide)]
  simp only [BitVec.add_assoc]; rfl

private theorem ptsToUninit_48_slots_add (b o : BitVec 64) :
    ptsToUninit (b + o) 48 =
      (ptsToUninit (b + o) 16 ∗ ptsToUninit (b + (o + 0x10#64)) 16 ∗
       ptsToUninit (b + (o + 0x20#64)) 16) := by
  rw [ptsToUninit_48_slots (b + o)]; simp only [BitVec.add_assoc]

/-- Pre-split `ptsToUninit base 393` (`0x189` B) into the 26 exact store slots written by Rust's
inline `PolyDecoder::new` (`24 × 16` B `stp` + `8` B `str` + `1` B `strb`). -/
theorem ptsToUninit_393_slots (base : BitVec 64) :
    ptsToUninit base 0x189 =
      (ptsToUninit base 16 ∗ ptsToUninit (base + 0x10#64) 16 ∗
       ptsToUninit (base + 0x20#64) 16 ∗ ptsToUninit (base + 0x30#64) 16 ∗
       ptsToUninit (base + 0x40#64) 16 ∗ ptsToUninit (base + 0x50#64) 16 ∗
       ptsToUninit (base + 0x60#64) 16 ∗ ptsToUninit (base + 0x70#64) 16 ∗
       ptsToUninit (base + 0x80#64) 16 ∗ ptsToUninit (base + 0x90#64) 16 ∗
       ptsToUninit (base + 0xa0#64) 16 ∗ ptsToUninit (base + 0xb0#64) 16 ∗
       ptsToUninit (base + 0xc0#64) 16 ∗ ptsToUninit (base + 0xd0#64) 16 ∗
       ptsToUninit (base + 0xe0#64) 16 ∗ ptsToUninit (base + 0xf0#64) 16 ∗
       ptsToUninit (base + 0x100#64) 16 ∗ ptsToUninit (base + 0x110#64) 16 ∗
       ptsToUninit (base + 0x120#64) 16 ∗ ptsToUninit (base + 0x130#64) 16 ∗
       ptsToUninit (base + 0x140#64) 16 ∗ ptsToUninit (base + 0x150#64) 16 ∗
       ptsToUninit (base + 0x160#64) 16 ∗ ptsToUninit (base + 0x170#64) 16 ∗
       ptsToUninit (base + 0x180#64) 8 ∗ ptsToUninit (base + 0x188#64) 1) := by
  have hs0 : ptsToUninit base 0x189 =
      (ptsToUninit base 48 ∗ ptsToUninit (base + 0x30#64) 48 ∗
       ptsToUninit (base + 0x60#64) 48 ∗ ptsToUninit (base + 0x90#64) 48 ∗
       ptsToUninit (base + 0xc0#64) 48 ∗ ptsToUninit (base + 0xf0#64) 48 ∗
       ptsToUninit (base + 0x120#64) 48 ∗ ptsToUninit (base + 0x150#64) 48 ∗
       ptsToUninit (base + 0x180#64) 8 ∗ ptsToUninit (base + 0x188#64) 1) := by
    rw [ptsToUninit_split2 base 48 345 (by decide),
        ptsToUninit_split2 (base + 0x30#64) 48 297 (by decide),
        ptsToUninit_split2 ((base + 0x30#64) + 0x30#64) 48 249 (by decide),
        ptsToUninit_split2 (((base + 0x30#64) + 0x30#64) + 0x30#64) 48 201 (by decide),
        ptsToUninit_split2 ((((base + 0x30#64) + 0x30#64) + 0x30#64) + 0x30#64) 48 153 (by decide),
        ptsToUninit_split2 (((((base + 0x30#64) + 0x30#64) + 0x30#64) + 0x30#64) + 0x30#64) 48 105 (by decide),
        ptsToUninit_split2 ((((((base + 0x30#64) + 0x30#64) + 0x30#64) + 0x30#64) + 0x30#64) + 0x30#64) 48 57 (by decide),
        ptsToUninit_split2 (((((((base + 0x30#64) + 0x30#64) + 0x30#64) + 0x30#64) + 0x30#64) + 0x30#64) + 0x30#64) 48 9 (by decide),
        ptsToUninit_split2 ((((((((base + 0x30#64) + 0x30#64) + 0x30#64) + 0x30#64) + 0x30#64) + 0x30#64) + 0x30#64) + 0x30#64) 8 1 (by decide)]
    simp only [BitVec.add_assoc]; rfl
  rw [hs0, ptsToUninit_48_slots base,
      ptsToUninit_48_slots_add base 0x30#64, ptsToUninit_48_slots_add base 0x60#64,
      ptsToUninit_48_slots_add base 0x90#64, ptsToUninit_48_slots_add base 0xc0#64,
      ptsToUninit_48_slots_add base 0xf0#64, ptsToUninit_48_slots_add base 0x120#64,
      ptsToUninit_48_slots_add base 0x150#64]
  simp only [sepConj_assoc]; rfl

@[expose] def emptySetBytes : List (BitVec 8) :=
  leBytes64 0#64 ++ leBytes64 2#64 ++ leBytes64 0#64

@[expose] def emptySetPairBytes : List (BitVec 8) :=
  (leBytes64 0#64 ++ leBytes64 2#64) ++
  ((leBytes64 0#64 ++ leBytes64 0#64) ++ (leBytes64 2#64 ++ leBytes64 0#64))

private theorem ptsTo_emptySetOwn (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (hbnd : ptr.toNat + 24 ≤ 2 ^ 64) :
    ptsTo ptr .full emptySetBytes ⊢ SortedSetPtOwn block ptr .full SortedSetPt.new := by
  unfold SortedSetPtOwn SpqrFlatVecOwn SortedSetPt.new ptListLeBytes emptySetBytes
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 2#64)
  simp only [↓reduceIte, sepConj_emp]
  apply pure_sepConj_intro_left ⟨hbnd, rfl, Nat.zero_le _, by decide, by decide,
    by decide, by decide, by have := (2#64 : BitVec 64).isLt; omega⟩
  rw [List.append_assoc, ptsTo_append (by decide), ptsTo_append (by decide)]
  simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc]
  change (ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 2#64 ∗
    ptsToU64 (ptr + 16#64) .full 0#64) ⊢ _
  sep_cancel

section IrreducibleSortedSet

attribute [local irreducible] SortedSetPtOwn

private theorem ptsTo_emptySetPairOwn (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (hbnd : ptr.toNat + 48 ≤ 2 ^ 64) :
    (ptsTo ptr .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
      ptsTo (ptr + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
      ptsTo (ptr + 32#64) .full (leBytes64 2#64 ++ leBytes64 0#64)) ⊢
      (SortedSetPtOwn block ptr .full SortedSetPt.new ∗
        SortedSetPtOwn block (ptr + 24#64) .full SortedSetPt.new) := by
  have heq1 :
      (ptsTo ptr .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
        ptsTo (ptr + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
        ptsTo (ptr + 32#64) .full (leBytes64 2#64 ++ leBytes64 0#64)) =
      ptsTo ptr .full emptySetPairBytes := by
    unfold emptySetPairBytes
    rw [ptsTo_append (bs1 := leBytes64 0#64 ++ leBytes64 2#64) (by decide),
        ptsTo_append (bs1 := leBytes64 0#64 ++ leBytes64 0#64) (by decide)]
    have h16a : (leBytes64 0#64 ++ leBytes64 2#64).length = 16 := rfl
    have h16b : (leBytes64 0#64 ++ leBytes64 0#64).length = 16 := rfl
    rw [h16a, h16b]
    change _ =
      (ptsTo ptr .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
        ptsTo (ptr + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
        ptsTo (ptr + 16#64 + 16#64) .full (leBytes64 2#64 ++ leBytes64 0#64))
    rw [BitVec.add_assoc]; rfl
  have heq2 : emptySetPairBytes = emptySetBytes ++ emptySetBytes := by decide
  have hbnd2 : (ptr + 24#64).toNat + 24 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 24) (n2 := 24) hbnd
  rw [heq1, heq2, ptsTo_append (by decide)]
  change (ptsTo ptr .full emptySetBytes ∗ ptsTo (ptr + 24#64) .full emptySetBytes) ⊢ _
  exact sepConj_mono (ptsTo_emptySetOwn block ptr (by omega))
    (ptsTo_emptySetOwn block (ptr + 24#64) hbnd2)

theorem ptsTo_emptyPolyDecoderOwn (block : BitVec 64 → Nat → SepProp) (base : BitVec 64)
    (ptsNeeded : Nat) (pad7 : List (BitVec 8))
    (hbnd : base.toNat + 0x190 ≤ 2 ^ 64) (hpts : ptsNeeded < 2 ^ 64) (hpad : pad7.length = 7) :
    (ptsTo base .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
      ptsTo (base + 0x10#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
      ptsTo (base + 0x20#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗
      ptsTo (base + 0x30#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
      ptsTo (base + 0x40#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
      ptsTo (base + 0x50#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗
      ptsTo (base + 0x60#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
      ptsTo (base + 0x70#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
      ptsTo (base + 0x80#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗
      ptsTo (base + 0x90#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
      ptsTo (base + 0xa0#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
      ptsTo (base + 0xb0#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗
      ptsTo (base + 0xc0#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
      ptsTo (base + 0xd0#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
      ptsTo (base + 0xe0#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗
      ptsTo (base + 0xf0#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
      ptsTo (base + 0x100#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
      ptsTo (base + 0x110#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗
      ptsTo (base + 0x120#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
      ptsTo (base + 0x130#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
      ptsTo (base + 0x140#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗
      ptsTo (base + 0x150#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
      ptsTo (base + 0x160#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
      ptsTo (base + 0x170#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗
      ptsToU64 (base + 0x180#64) .full (BitVec.ofNat 64 ptsNeeded) ∗
      ptsToU8 (base + 0x188#64) .full 0#8 ∗
      ptsTo (base + 0x189#64) .full pad7) ⊢
      PolyDecoderOwn block base .full (emptyPolyDecoder ptsNeeded) := by
  have hp0 := ptsTo_emptySetPairOwn block base (by omega)
  have hp1 := ptsTo_emptySetPairOwn block (base + 0x30#64) (add_ofNat_bound (n1 := 0x30) (n2 := 48) (by omega))
  have hp2 := ptsTo_emptySetPairOwn block (base + 0x60#64) (add_ofNat_bound (n1 := 0x60) (n2 := 48) (by omega))
  have hp3 := ptsTo_emptySetPairOwn block (base + 0x90#64) (add_ofNat_bound (n1 := 0x90) (n2 := 48) (by omega))
  have hp4 := ptsTo_emptySetPairOwn block (base + 0xc0#64) (add_ofNat_bound (n1 := 0xc0) (n2 := 48) (by omega))
  have hp5 := ptsTo_emptySetPairOwn block (base + 0xf0#64) (add_ofNat_bound (n1 := 0xf0) (n2 := 48) (by omega))
  have hp6 := ptsTo_emptySetPairOwn block (base + 0x120#64) (add_ofNat_bound (n1 := 0x120) (n2 := 48) (by omega))
  have hp7 := ptsTo_emptySetPairOwn block (base + 0x150#64) (add_ofNat_bound (n1 := 0x150) (n2 := 48) (by omega))
  simp only [BitVec.add_assoc] at hp1 hp2 hp3 hp4 hp5 hp6 hp7
  unfold PolyDecoderOwn emptyPolyDecoder
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  dsimp only [Bool.false_eq_true, ↓reduceIte]
  apply pure_sepConj_intro_left ⟨hbnd, rfl, hpts, hpad⟩
  dsimp only [List.replicate, SortedSetSliceOwn]
  simp only [BitVec.add_assoc, sepConj_emp]
  sep_rw [hp0, hp1, hp2, hp3]
  sep_rw [hp4, hp5, hp6, hp7]
  sep_cancel

end IrreducibleSortedSet

/-! ## 5. NEON 24 / 48 / 96-Byte Splits & `PolyEncoderOwn` Tag / Drop Helpers -/

theorem relocatable_auth_dk_ct1 {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (u : CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSentCt1Received (spqrAuthApi F)) :
    Relocatable 96 (fun p =>
      AuthenticatorOwn block p .full u.auth ∗
      SpqrByteVecOwn block (p + 0x30#64) .full u.dk ∗
      SpqrByteVecOwn block (p + 0x48#64) .full u.ct1) := by
  have h1 := Relocatable.seq (relocatable_authenticatorOwn block u.auth)
    (relocatable_spqrByteVecOwn block u.dk)
  have h2 := Relocatable.seq h1 (relocatable_spqrByteVecOwn block u.ct1)
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h2
  · change ((AuthenticatorOwn block p .full u.auth ∗
      SpqrByteVecOwn block (p + 0x30#64) .full u.dk) ∗
      SpqrByteVecOwn block (p + 0x48#64) .full u.ct1) ⊢ _
    sep_perm
  · change _ ⊢ ((AuthenticatorOwn block p .full u.auth ∗
      SpqrByteVecOwn block (p + 0x30#64) .full u.dk) ∗
      SpqrByteVecOwn block (p + 0x48#64) .full u.ct1)
    sep_perm

private theorem bytes_48_eq {bs : List (BitVec 8)} (h : bs.length = 48) :
    bs = leBytes128 (word128OfBytesLE bs 0) ++
         (leBytes128 (word128OfBytesLE bs 16) ++
          leBytes128 (word128OfBytesLE bs 32)) := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
  have h2 : (bs.drop 16).take 16 ++ (bs.drop 32).take 16 = (bs.drop 16).take 32 := by
    rw [show bs.drop 32 = (bs.drop 16).drop 16 by rw [List.drop_drop], ← List.take_add]
  have h1 : (bs.drop 0).take 16 ++ (bs.drop 16).take 32 = bs.take 48 := by
    rw [List.drop_zero, ← List.take_add]
  rw [h2, h1, List.take_of_length_le (by omega)]

theorem ptsTo_48_split (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 48) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE bs 32))) := by
  conv_lhs => rw [bytes_48_eq h]
  rw [ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [AtomSep.Pure.leBytes128_length, BitVec.add_assoc]
  rfl

theorem ptsTo_48_split_add (b o : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 48) :
    ptsTo (b + o) .full bs =
      (ptsTo (b + o) .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (b + (o + 16#64)) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (b + (o + 32#64)) .full (leBytes128 (word128OfBytesLE bs 32))) := by
  rw [ptsTo_48_split (b + o) h]; simp only [BitVec.add_assoc]

private theorem bytes_96_eq {bs : List (BitVec 8)} (h : bs.length = 96) :
    bs = leBytes128 (word128OfBytesLE bs 0) ++
         (leBytes128 (word128OfBytesLE bs 16) ++
          (leBytes128 (word128OfBytesLE bs 32) ++
           (leBytes128 (word128OfBytesLE bs 48) ++
            (leBytes128 (word128OfBytesLE bs 64) ++
             leBytes128 (word128OfBytesLE bs 80))))) := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
  have h5 : (bs.drop 64).take 16 ++ (bs.drop 80).take 16 = (bs.drop 64).take 32 := by
    rw [show bs.drop 80 = (bs.drop 64).drop 16 by rw [List.drop_drop], ← List.take_add]
  have h4 : (bs.drop 48).take 16 ++ (bs.drop 64).take 32 = (bs.drop 48).take 48 := by
    rw [show bs.drop 64 = (bs.drop 48).drop 16 by rw [List.drop_drop], ← List.take_add]
  have h3 : (bs.drop 32).take 16 ++ (bs.drop 48).take 48 = (bs.drop 32).take 64 := by
    rw [show bs.drop 48 = (bs.drop 32).drop 16 by rw [List.drop_drop], ← List.take_add]
  have h2 : (bs.drop 16).take 16 ++ (bs.drop 32).take 64 = (bs.drop 16).take 80 := by
    rw [show bs.drop 32 = (bs.drop 16).drop 16 by rw [List.drop_drop], ← List.take_add]
  have h1 : (bs.drop 0).take 16 ++ (bs.drop 16).take 80 = bs.take 96 := by
    rw [List.drop_zero, ← List.take_add]
  rw [h5, h4, h3, h2, h1, List.take_of_length_le (by omega)]

theorem ptsTo_96_split (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 96) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (p + 48#64) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
       ptsTo (p + 64#64) .full (leBytes128 (word128OfBytesLE bs 64)) ∗
       ptsTo (p + 80#64) .full (leBytes128 (word128OfBytesLE bs 80))) := by
  conv_lhs => rw [bytes_96_eq h]
  rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp),
      ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [AtomSep.Pure.leBytes128_length, BitVec.add_assoc]
  rfl

theorem ptsTo_96_split_add (b o : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 96) :
    ptsTo (b + o) .full bs =
      (ptsTo (b + o) .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (b + (o + 16#64)) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (b + (o + 32#64)) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (b + (o + 48#64)) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
       ptsTo (b + (o + 64#64)) .full (leBytes128 (word128OfBytesLE bs 64)) ∗
       ptsTo (b + (o + 80#64)) .full (leBytes128 (word128OfBytesLE bs 80))) := by
  rw [ptsTo_96_split (b + o) h]; simp only [BitVec.add_assoc]

theorem pair_u32_pad4_uninit8 (ptr : BitVec 64) (w : BitVec 32) (pad : List (BitVec 8))
    (hpad : pad.length = 4) (_hbnd : ptr.toNat + 8 ≤ 2 ^ 64) :
    (ptsToU32 ptr .full w ∗ ptsTo (ptr + 4#64) .full pad) ⊢ |==> ptsToUninit ptr 8 := by
  have heq : (ptsToU32 ptr .full w ∗ ptsTo (ptr + 4#64) .full pad) =
      ptsTo ptr .full (leBytes32 w ++ pad) := by
    change (ptsTo ptr .full (leBytes32 w) ∗ ptsTo (ptr + 4#64) .full pad) = _
    rw [ptsTo_append (by simp [hpad])]
    have hl : (leBytes32 w).length = 4 := by simp
    rw [hl]
  have hlen : (leBytes32 w ++ pad).length = 8 := by simp [hpad]
  rw [heq]; simpa only [hlen] using ptsTo_uninit_of_full ptr (leBytes32 w ++ pad)

theorem polyEncoder_prepare_drop (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (enc : PolyEncoder) :
    PolyEncoderOwn block ptr .full enc ⊢
      |==> (ptsToUninit ptr 8 ∗ ptsToUninit (ptr + 0x188#64) 8 ∗
            match enc.s with
            | .points pts => ⌜pts.length = 16⌝ ∗ PointSliceOwn block (ptr + 8#64) .full pts
            | .polys polys => ⌜polys.length = 16⌝ ∗ PolySliceOwn block (ptr + 8#64) .full polys) := by
  unfold PolyEncoderOwn
  apply sepExists_elim; intro pad0; apply sepExists_elim; intro pad1
  apply pure_sepConj_elim_left; rintro ⟨hbnd, hpad0, hpad1⟩
  have hhi_bnd := add_ofNat_bound (n1 := 0x188) (n2 := 8) hbnd
  have h18c : ptr + 0x18c#64 = (ptr + 0x188#64) + 4#64 := by rw [BitVec.add_assoc]; rfl
  have hhi := pair_u32_pad4_uninit8 (ptr + 0x188#64) enc.idx pad1 hpad1 hhi_bnd
  rw [← h18c] at hhi
  cases hs : enc.s with
  | points pts =>
    dsimp only; sep_rw [pair_u32_pad4_uninit8 ptr 0#32 pad0 hpad0 (by omega), hhi]
    refine Entails.trans ?_ (bupd_intro _); sep_cancel
  | polys polys =>
    dsimp only; sep_rw [pair_u32_pad4_uninit8 ptr 1#32 pad0 hpad0 (by omega), hhi]
    refine Entails.trans ?_ (bupd_intro _); sep_cancel

theorem merge_self_1f8 (ptr : BitVec 64) :
    (ptsToUninit ptr 8 ∗ ptsToUninit (ptr + 8#64) 0x180 ∗
      ptsToUninit (ptr + 0x188#64) 8 ∗ ptsToUninit (ptr + 0x190#64) 0x68) =
      ptsToUninit ptr 0x1f8 := by
  have ha1 : ptr + 0x190#64 = (ptr + 0x188#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : ptr + 0x188#64 = (ptr + 8#64) + BitVec.ofNat 64 0x180 := by rw [BitVec.add_assoc]; rfl
  rw [ha1, ← ptsToUninit_add (by decide : 8 + 0x68 ≤ 2 ^ 64),
      ha2, ← ptsToUninit_add (by decide : 0x180 + (8 + 0x68) ≤ 2 ^ 64),
      ← ptsToUninit_add (by decide : 8 + (0x180 + (8 + 0x68)) ≤ 2 ^ 64)]

private theorem u32_pad4_eq_u64 (ptr : BitVec 64) (tag : BitVec 32) (pad0 : List (BitVec 8))
    (hpad0 : pad0.length = 4) (_hbnd : ptr.toNat + 8 ≤ 2 ^ 64) :
    (ptsToU32 ptr .full tag ∗ ptsTo (ptr + 4#64) .full pad0) =
      ptsToU64 ptr .full (word64OfBytesLE (leBytes32 tag ++ pad0) 0) := by
  have h1 : (ptsToU32 ptr .full tag ∗ ptsTo (ptr + 4#64) .full pad0) =
      ptsTo ptr .full (leBytes32 tag ++ pad0) := by
    change (ptsTo ptr .full (leBytes32 tag) ∗ ptsTo (ptr + 4#64) .full pad0) = _
    rw [ptsTo_append (by simp [hpad0])]
    have hl : (leBytes32 tag).length = 4 := by simp
    rw [hl]
  have h2 : leBytes64 (word64OfBytesLE (leBytes32 tag ++ pad0) 0) = leBytes32 tag ++ pad0 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [hpad0])]; simp [hpad0]
  change _ = ptsTo ptr .full (leBytes64 (word64OfBytesLE (leBytes32 tag ++ pad0) 0))
  rw [h1, h2]

theorem polyEncoder_expose_word0 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (enc : PolyEncoder) :
    PolyEncoderOwn block ptr .full enc ⊢
      ∃ₛ w0 : BitVec 64, ∃ₛ EncRest : SepProp,
        ⌜w0 ≠ 2#64 ∧ (ptsToU64 ptr .full w0 ∗ EncRest ⊢ PolyEncoderOwn block ptr .full enc)⌝ ∗
        ptsToU64 ptr .full w0 ∗ EncRest := by
  let Goal := ∃ₛ w0 : BitVec 64, ∃ₛ EncRest : SepProp,
    ⌜w0 ≠ 2#64 ∧ (ptsToU64 ptr .full w0 ∗ EncRest ⊢ PolyEncoderOwn block ptr .full enc)⌝ ∗
    ptsToU64 ptr .full w0 ∗ EncRest
  change PolyEncoderOwn block ptr .full enc ⊢ Goal
  unfold PolyEncoderOwn
  apply sepExists_elim; intro pad0; apply sepExists_elim; intro pad1
  apply pure_sepConj_elim_left; rintro ⟨hbnd, hpad0, hpad1⟩
  cases hs : enc.s with
  | points pts =>
    dsimp only
    refine Entails.trans
      (by sep_perm : _ ⊢ ⌜pts.length = 16⌝ ∗
        (ptsTo (ptr + 4#64) .full pad0 ∗ ptsToU32 (ptr + 0x188#64) .full enc.idx ∗
          ptsTo (ptr + 0x18c#64) .full pad1 ∗ ptsToU32 ptr .full 0#32 ∗
          PointSliceOwn block (ptr + 8#64) .full pts)) ?_
    apply pure_sepConj_elim_left; intro h16
    have hw := u32_pad4_eq_u64 ptr 0#32 pad0 hpad0 (by omega)
    have hne := polyEncoder_word0_ne_two (Or.inl rfl) hpad0
    let w0 := word64OfBytesLE (leBytes32 0#32 ++ pad0) 0
    let EncRest := ptsToU32 (ptr + 0x188#64) .full enc.idx ∗
      ptsTo (ptr + 0x18c#64) .full pad1 ∗ PointSliceOwn block (ptr + 8#64) .full pts
    have hfold : ptsToU64 ptr .full w0 ∗ EncRest ⊢ PolyEncoderOwn block ptr .full enc := by
      unfold PolyEncoderOwn; rw [hs]; dsimp only
      refine Entails.trans ?_ (sepExists_intro _ pad0)
      refine Entails.trans ?_ (sepExists_intro _ pad1)
      apply pure_sepConj_intro_left ⟨hbnd, hpad0, hpad1⟩
      dsimp only [w0, EncRest]; rw [← hw]
      refine Entails.trans ?_
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_intro_left h16 (Entails.refl _)))))
      sep_cancel
    dsimp only [Goal]
    refine Entails.trans ?_ (sepExists_intro _ w0)
    refine Entails.trans ?_ (sepExists_intro _ EncRest)
    apply pure_sepConj_intro_left ⟨hne, hfold⟩
    dsimp only [w0, EncRest]; rw [← hw]; sep_cancel
  | polys polys =>
    dsimp only
    refine Entails.trans
      (by sep_perm : _ ⊢ ⌜polys.length = 16⌝ ∗
        (ptsTo (ptr + 4#64) .full pad0 ∗ ptsToU32 (ptr + 0x188#64) .full enc.idx ∗
          ptsTo (ptr + 0x18c#64) .full pad1 ∗ ptsToU32 ptr .full 1#32 ∗
          PolySliceOwn block (ptr + 8#64) .full polys)) ?_
    apply pure_sepConj_elim_left; intro h16
    have hw := u32_pad4_eq_u64 ptr 1#32 pad0 hpad0 (by omega)
    have hne := polyEncoder_word0_ne_two (Or.inr rfl) hpad0
    let w0 := word64OfBytesLE (leBytes32 1#32 ++ pad0) 0
    let EncRest := ptsToU32 (ptr + 0x188#64) .full enc.idx ∗
      ptsTo (ptr + 0x18c#64) .full pad1 ∗ PolySliceOwn block (ptr + 8#64) .full polys
    have hfold : ptsToU64 ptr .full w0 ∗ EncRest ⊢ PolyEncoderOwn block ptr .full enc := by
      unfold PolyEncoderOwn; rw [hs]; dsimp only
      refine Entails.trans ?_ (sepExists_intro _ pad0)
      refine Entails.trans ?_ (sepExists_intro _ pad1)
      apply pure_sepConj_intro_left ⟨hbnd, hpad0, hpad1⟩
      dsimp only [w0, EncRest]; rw [← hw]
      refine Entails.trans ?_
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_intro_left h16 (Entails.refl _)))))
      sep_cancel
    dsimp only [Goal]
    refine Entails.trans ?_ (sepExists_intro _ w0)
    refine Entails.trans ?_ (sepExists_intro _ EncRest)
    apply pure_sepConj_intro_left ⟨hne, hfold⟩
    dsimp only [w0, EncRest]; rw [← hw]; sep_cancel

/-! ## 4. Shared VDec / Spatial Byte-Block & Flag Helpers -/

theorem abiCallOk_frame_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (h : AbiCallOk onExit pc ctx { stackNeed := spec.stackNeed, pre := fun rb => ctx ∗ spec.pre rb, post := spec.post }) :
    AbiCallOk onExit pc ctx spec := by
  intro rb cap hsp hstack
  exact Reaches.mono_pre (Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) (by dsimp only; sep_perm))
    (h rb cap hsp hstack)

theorem leBytes64_eq_self (bs : List (BitVec 8)) (h : bs.length = 8) :
    leBytes64 (word64OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega), List.drop_zero, List.take_of_length_le (by omega)]

theorem leBytes128_eq_self (bs : List (BitVec 8)) (h : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega), List.drop_zero, List.take_of_length_le (by omega)]

theorem ptsTo_split_at (p : BitVec 64) (bs : List (BitVec 8)) (k : Nat)
    (hk : k ≤ bs.length) (hb : bs.length ≤ 2 ^ 64 := by omega) :
    ptsTo p .full bs = (ptsTo p .full (bs.take k) ∗ ptsTo (p + BitVec.ofNat 64 k) .full (bs.drop k)) := by
  conv_lhs => rw [(List.take_append_drop k bs).symm]
  rw [ptsTo_append (by simp; omega), show (bs.take k).length = k by simp [hk]]

theorem ptsTo_24_to_16_8 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 24) :
    ptsTo p .full bs = (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full (bs.drop 16)) :=
  ptsTo_split_at p bs 16 (by omega) (by omega)

theorem ptsTo_48_to_3x16 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 48) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗ ptsTo (p + 32#64) .full (bs.drop 32)) := by
  rw [ptsTo_split_at p bs 16 (by omega) (by omega), ptsTo_split_at (p + 16#64) (bs.drop 16) 16 (by simp [h]) (by simp [h])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]

theorem ptsTo_64_to_4x16 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗
       ptsTo (p + 32#64) .full ((bs.drop 32).take 16) ∗ ptsTo (p + 48#64) .full (bs.drop 48)) := by
  rw [ptsTo_split_at p bs 16 (by omega) (by omega), ptsTo_48_to_3x16 (p + 16#64) (bs.drop 16) (by simp [h])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]

theorem ptsTo_96_to_6x16 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 96) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗
       ptsTo (p + 32#64) .full ((bs.drop 32).take 16) ∗ ptsTo (p + 48#64) .full ((bs.drop 48).take 16) ∗
       ptsTo (p + 64#64) .full ((bs.drop 64).take 16) ∗ ptsTo (p + 80#64) .full (bs.drop 80)) := by
  rw [ptsTo_split_at p bs 48 (by omega) (by omega), ptsTo_48_to_3x16 p (bs.take 48) (by simp [h]),
      ptsTo_48_to_3x16 (p + 48#64) (bs.drop 48) (by simp [h])]
  simp only [List.take_take, List.drop_take, List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd,
    Nat.min_eq_left (by decide : 16 ≤ 48), Nat.min_eq_left (by decide : 16 ≤ 32), Nat.reduceSub, Nat.reduceAdd,
    show (bs.take 48).drop 32 = (bs.drop 32).take 16 by rw [List.drop_take], sepConj_assoc]

theorem ptsTo_128_to_8x16 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 128) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗
       ptsTo (p + 32#64) .full ((bs.drop 32).take 16) ∗ ptsTo (p + 48#64) .full ((bs.drop 48).take 16) ∗
       ptsTo (p + 64#64) .full ((bs.drop 64).take 16) ∗ ptsTo (p + 80#64) .full ((bs.drop 80).take 16) ∗
       ptsTo (p + 96#64) .full ((bs.drop 96).take 16) ∗ ptsTo (p + 112#64) .full (bs.drop 112)) := by
  rw [ptsTo_split_at p bs 64 (by omega) (by omega), ptsTo_64_to_4x16 p (bs.take 64) (by simp [h]),
      ptsTo_64_to_4x16 (p + 64#64) (bs.drop 64) (by simp [h])]
  simp only [List.take_take, List.drop_take, List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd,
    Nat.min_eq_left (by decide : 16 ≤ 64), Nat.min_eq_left (by decide : 16 ≤ 48),
    Nat.min_eq_left (by decide : 16 ≤ 32), Nat.reduceSub, Nat.reduceAdd,
    show (bs.take 64).drop 48 = (bs.drop 48).take 16 by rw [List.drop_take], sepConj_assoc]

theorem ptsTo_96_join_rt (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 96) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
     ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
     ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 32).take 16) 0)) ∗
     ptsTo (p + 48#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 48).take 16) 0)) ∗
     ptsTo (p + 64#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0)) ∗
     ptsTo (p + 80#64) .full (leBytes128 (word128OfBytesLE (bs.drop 80) 0))) = ptsTo p .full bs := by
  rw [leBytes128_eq_self _ (by simp [h]), leBytes128_eq_self _ (by simp [h]),
      leBytes128_eq_self _ (by simp [h]), leBytes128_eq_self _ (by simp [h]),
      leBytes128_eq_self _ (by simp [h]), leBytes128_eq_self _ (by simp [h]), ← ptsTo_96_to_6x16 p bs h]

theorem ptsTo_128_join_rt (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 128) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
     ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
     ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 32).take 16) 0)) ∗
     ptsTo (p + 48#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 48).take 16) 0)) ∗
     ptsTo (p + 64#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0)) ∗
     ptsTo (p + 80#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 80).take 16) 0)) ∗
     ptsTo (p + 96#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 96).take 16) 0)) ∗
     ptsTo (p + 112#64) .full (leBytes128 (word128OfBytesLE (bs.drop 112) 0))) = ptsTo p .full bs := by
  rw [leBytes128_eq_self _ (by simp [h]), leBytes128_eq_self _ (by simp [h]),
      leBytes128_eq_self _ (by simp [h]), leBytes128_eq_self _ (by simp [h]),
      leBytes128_eq_self _ (by simp [h]), leBytes128_eq_self _ (by simp [h]),
      leBytes128_eq_self _ (by simp [h]), leBytes128_eq_self _ (by simp [h]), ← ptsTo_128_to_8x16 p bs h]

theorem spqrByteVecOwn_unpack (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block hdrPtr .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp else ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap) := by
  unfold SpqrByteVecOwn; simp only [↓reduceIte]; exact Entails.rfl

theorem spqrOptByteVecOwn_some_elim (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrOptByteVecOwn block hdrPtr .full (some bs) ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp else ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap) := by
  unfold SpqrOptByteVecOwn SpqrByteVecOwn; simp only [↓reduceIte]; exact Entails.rfl

private theorem pair64_at (p off a b : BitVec 64) :
    (ptsToU64 (p + off) .full a ∗ ptsToU64 (p + (off + 8#64)) .full b) = ptsTo (p + off) .full (leBytes64 a ++ leBytes64 b) := by
  change (ptsTo (p + off) .full (leBytes64 a) ∗ ptsTo (p + (off + 8#64)) .full (leBytes64 b)) = _
  rw [← BitVec.add_assoc, ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]

theorem ptsToU64_48_emptyPolyDecoderOwn (block : BitVec 64 → Nat → SepProp) (base : BitVec 64)
    (ptsNeeded : Nat) (pad7 : List (BitVec 8))
    (hbnd : base.toNat + 0x190 ≤ 2 ^ 64) (hpts : ptsNeeded < 2 ^ 64) (hpad : pad7.length = 7) :
    (ptsToU64 base .full 0#64 ∗ ptsToU64 (base + 8#64) .full 2#64 ∗ ptsToU64 (base + 16#64) .full 0#64 ∗
     ptsToU64 (base + 24#64) .full 0#64 ∗ ptsToU64 (base + 32#64) .full 2#64 ∗ ptsToU64 (base + 40#64) .full 0#64 ∗
     ptsToU64 (base + 48#64) .full 0#64 ∗ ptsToU64 (base + 56#64) .full 2#64 ∗ ptsToU64 (base + 64#64) .full 0#64 ∗
     ptsToU64 (base + 72#64) .full 0#64 ∗ ptsToU64 (base + 80#64) .full 2#64 ∗ ptsToU64 (base + 88#64) .full 0#64 ∗
     ptsToU64 (base + 96#64) .full 0#64 ∗ ptsToU64 (base + 104#64) .full 2#64 ∗ ptsToU64 (base + 112#64) .full 0#64 ∗
     ptsToU64 (base + 120#64) .full 0#64 ∗ ptsToU64 (base + 128#64) .full 2#64 ∗ ptsToU64 (base + 136#64) .full 0#64 ∗
     ptsToU64 (base + 144#64) .full 0#64 ∗ ptsToU64 (base + 152#64) .full 2#64 ∗ ptsToU64 (base + 160#64) .full 0#64 ∗
     ptsToU64 (base + 168#64) .full 0#64 ∗ ptsToU64 (base + 176#64) .full 2#64 ∗ ptsToU64 (base + 184#64) .full 0#64 ∗
     ptsToU64 (base + 192#64) .full 0#64 ∗ ptsToU64 (base + 200#64) .full 2#64 ∗ ptsToU64 (base + 208#64) .full 0#64 ∗
     ptsToU64 (base + 216#64) .full 0#64 ∗ ptsToU64 (base + 224#64) .full 2#64 ∗ ptsToU64 (base + 232#64) .full 0#64 ∗
     ptsToU64 (base + 240#64) .full 0#64 ∗ ptsToU64 (base + 248#64) .full 2#64 ∗ ptsToU64 (base + 256#64) .full 0#64 ∗
     ptsToU64 (base + 264#64) .full 0#64 ∗ ptsToU64 (base + 272#64) .full 2#64 ∗ ptsToU64 (base + 280#64) .full 0#64 ∗
     ptsToU64 (base + 288#64) .full 0#64 ∗ ptsToU64 (base + 296#64) .full 2#64 ∗ ptsToU64 (base + 304#64) .full 0#64 ∗
     ptsToU64 (base + 312#64) .full 0#64 ∗ ptsToU64 (base + 320#64) .full 2#64 ∗ ptsToU64 (base + 328#64) .full 0#64 ∗
     ptsToU64 (base + 336#64) .full 0#64 ∗ ptsToU64 (base + 344#64) .full 2#64 ∗ ptsToU64 (base + 352#64) .full 0#64 ∗
     ptsToU64 (base + 360#64) .full 0#64 ∗ ptsToU64 (base + 368#64) .full 2#64 ∗ ptsToU64 (base + 376#64) .full 0#64 ∗
     ptsToU64 (base + 384#64) .full (BitVec.ofNat 64 ptsNeeded) ∗ ptsToU8 (base + 392#64) .full 0#8 ∗ ptsTo (base + 393#64) .full pad7) ⊢
      PolyDecoderOwn block base .full (emptyPolyDecoder ptsNeeded) := by
  have hp0 : (ptsToU64 base .full 0#64 ∗ ptsToU64 (base + 8#64) .full 2#64) = ptsTo base .full (leBytes64 0#64 ++ leBytes64 2#64) := by
    simpa [BitVec.add_zero] using pair64_at base 0#64 0#64 2#64
  refine Entails.trans ?_ (ptsTo_emptyPolyDecoderOwn block base ptsNeeded pad7 hbnd hpts hpad)
  sep_rw [Entails.of_eq hp0]
  repeat' first
    | sep_rw [Entails.of_eq (pair64_at base 16#64 0#64 0#64)] | sep_rw [Entails.of_eq (pair64_at base 32#64 2#64 0#64)]
    | sep_rw [Entails.of_eq (pair64_at base 48#64 0#64 2#64)] | sep_rw [Entails.of_eq (pair64_at base 64#64 0#64 0#64)]
    | sep_rw [Entails.of_eq (pair64_at base 80#64 2#64 0#64)] | sep_rw [Entails.of_eq (pair64_at base 96#64 0#64 2#64)]
    | sep_rw [Entails.of_eq (pair64_at base 112#64 0#64 0#64)] | sep_rw [Entails.of_eq (pair64_at base 128#64 2#64 0#64)]
    | sep_rw [Entails.of_eq (pair64_at base 144#64 0#64 2#64)] | sep_rw [Entails.of_eq (pair64_at base 160#64 0#64 0#64)]
    | sep_rw [Entails.of_eq (pair64_at base 176#64 2#64 0#64)] | sep_rw [Entails.of_eq (pair64_at base 192#64 0#64 2#64)]
    | sep_rw [Entails.of_eq (pair64_at base 208#64 0#64 0#64)] | sep_rw [Entails.of_eq (pair64_at base 224#64 2#64 0#64)]
    | sep_rw [Entails.of_eq (pair64_at base 240#64 0#64 2#64)] | sep_rw [Entails.of_eq (pair64_at base 256#64 0#64 0#64)]
    | sep_rw [Entails.of_eq (pair64_at base 272#64 2#64 0#64)] | sep_rw [Entails.of_eq (pair64_at base 288#64 0#64 2#64)]
    | sep_rw [Entails.of_eq (pair64_at base 304#64 0#64 0#64)] | sep_rw [Entails.of_eq (pair64_at base 320#64 2#64 0#64)]
    | sep_rw [Entails.of_eq (pair64_at base 336#64 0#64 2#64)] | sep_rw [Entails.of_eq (pair64_at base 352#64 0#64 0#64)]
    | sep_rw [Entails.of_eq (pair64_at base 368#64 2#64 0#64)]
  sep_perm

theorem cap_eq_zero_of_bv {cap : Nat} (h63 : cap < 2 ^ 63) (hz : BitVec.ofNat 64 cap = 0#64) : cap = 0 := by
  have ht := congrArg BitVec.toNat hz; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact ht

theorem ir_add_z_iff (a b : BitVec 64) : (AtomSep.addPState a b).z = true ↔ a + b = 0#64 := by
  unfold AtomSep.addPState AtomSep.AddWithCarry; bv_solve

theorem ir_add_c_1_iff (a : BitVec 64) : (AtomSep.addPState a 1#64).c = true ↔ a = BitVec.allOnes 64 := by
  unfold AtomSep.addPState AtomSep.AddWithCarry; bv_solve

theorem ir_cc_u64_iff (a b : BitVec 64) : (!(AtomSep.subPState a b).c) = true ↔ a.toNat < b.toNat := by
  have : a < b ↔ a.toNat < b.toNat := BitVec.lt_def
  rw [← this]; unfold AtomSep.subPState AtomSep.AddWithCarry; bv_solve

theorem ir_cs_u64_iff (a b : BitVec 64) : (AtomSep.subPState a b).c = true ↔ b.toNat ≤ a.toNat := by
  have : b ≤ a ↔ b.toNat ≤ a.toNat := BitVec.le_def
  rw [← this]; unfold AtomSep.subPState AtomSep.AddWithCarry; bv_solve

theorem ir_ls_u64_iff (a b : BitVec 64) :
    (!((AtomSep.subPState a b).c && !a == b)) = true ↔ a.toNat ≤ b.toNat := by
  have : a ≤ b ↔ a.toNat ≤ b.toNat := BitVec.le_def
  rw [← this]; unfold AtomSep.subPState AtomSep.AddWithCarry; bv_solve

theorem ir_pl_u64_iff (a b : BitVec 64) :
    (!(AtomSep.subPState a b).n) = true ↔ (a - b).toNat < 2 ^ 63 := by
  have hmsb : (!(a - b).msb) = true ↔ (a - b).toNat < 2 ^ 63 := by
    rw [Bool.not_eq_true', BitVec.msb_eq_false_iff_two_mul_lt]; omega
  rw [← hmsb]; unfold AtomSep.subPState AtomSep.AddWithCarry; bv_solve

end LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase
