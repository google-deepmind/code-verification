/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Core
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `NoHeaderReceived::recv_hdr_chunk` Base Helpers, Compare & Cleanup (`ChunkedRecvNoHdrBase`)

Consolidates pure non-panic inversion, NEON/64-bit constant-time `compare_prefix` symbolic
execution (`0x2c0..0x410`), `Vec<u8>` / `ekDec` / stack-frame spatial bridges, and shared
`0x4ac..0x4dc` deallocation & `SortedSet<Pt>` drop cleanup for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_nil ptsTo_append ptsToUninit_add ptsToUninit_remerge_eq ptsTo_uninit_of_full
  sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_intro sepExists_elim
  sepExists_sepConj_left pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro bupd_frame_l bupd_frame_r goal_bupd_trans
)
open AtomSep.Pure (
  readSlice writeSlice readSlice_length writeSlice_length
  leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.HMAC (toBEBytes hmacWith)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error Epoch Chunk SortedSetPt PolyDecoder Authenticator MlKem
  StatesResult isNonZero compare_prefix
  HEADER_SIZE ENCAPSULATION_KEY_SIZE spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn SpqrFlatVecOwn SortedSetPtOwn SortedSetSliceOwn PolyDecoderOwn
  SpqrErrorBytesMatch SpqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement DecoderRecvWf decodedMessage_some_length
  cap_ne_niche_words noHdrRecvHdrChunkAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)

attribute [local simp]
  AtomSep.Pure.leBytes16_length AtomSep.Pure.leBytes32_length
  AtomSep.Pure.leBytes64_length AtomSep.Pure.leBytes128_length

/-! ## 1. Common Arithmetic, SIMD/Callee-Saved & Spatial Combinators -/

theorem pure_intro_left {φ : Prop} {P : SepProp} (hφ : φ) : P ⊢ ⌜φ⌝ ∗ P :=
  pure_sepConj_intro_left hφ Entails.rfl

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem bv64_ofNat_ne_zero {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0#64 := fun hz => by
  have hto := congrArg BitVec.toNat hz
  rw [toNat_ofNat_lt hlt] at hto
  change n = 0 at hto; omega

theorem leBytes64_len (w : BitVec 64) : (leBytes64 w).length = 8 := rfl

theorem ws_len {bs patch : List (BitVec 8)} {off n : Nat}
    (hbs : bs.length = n) (hle : off + patch.length ≤ n) :
    (writeSlice bs off patch).length = n := by
  rw [writeSlice_length (by omega)]; exact hbs

theorem bupd_sep {P1 P2 Q1 Q2 : SepProp} (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  goal_bupd_trans _ (Q1 ∗ P2) _
    (Entails.trans (sepConj_mono_left P2 h1) (bupd_frame_r Q1 P2))
    (Entails.trans (sepConj_mono_right Q1 h2) (bupd_frame_l Q1 Q2))

theorem bupd_ptsTo_uninit (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat} (hlen : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  rw [← hlen]; exact ptsTo_uninit_of_full p bs

/-- Split `ptsToUninit (base + off)` along a list of byte sizes. -/
@[expose] def uninitList (base : BitVec 64) (off : Nat) : List Nat → SepProp
  | [] => emp
  | [n] => ptsToUninit (base + BitVec.ofNat 64 off) n
  | n :: ns => ptsToUninit (base + BitVec.ofNat 64 off) n ∗ uninitList base (off + n) ns

theorem uninitList_split (base : BitVec 64) :
    ∀ (off : Nat) (ns : List Nat) (tot : Nat), ns ≠ [] → ns.sum = tot → tot ≤ 2 ^ 64 →
      ptsToUninit (base + BitVec.ofNat 64 off) tot = uninitList base off ns
  | _, [], _, hne, _, _ => absurd rfl hne
  | off, [n], tot, _, hsum, _ => by
    have hn : n = tot := by simpa using hsum
    subst hn; rfl
  | off, n :: m :: rest, tot, _, hsum, htot => by
    have hsum' : n + (m :: rest).sum = tot := by simpa only [List.sum_cons] using hsum
    conv_lhs => rw [← hsum', ptsToUninit_add (by omega : n + (m :: rest).sum ≤ 2 ^ 64)]
    have haddr : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 n = base + BitVec.ofNat 64 (off + n) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [haddr, uninitList_split base (off + n) (m :: rest) (m :: rest).sum (List.cons_ne_nil _ _) rfl (by omega)]
    rfl

theorem uninitList0_split (base : BitVec 64) (ns : List Nat) (tot : Nat)
    (hne : ns ≠ []) (hsum : ns.sum = tot) (htot : tot ≤ 2 ^ 64 := by decide) :
    ptsToUninit base tot = uninitList base 0 ns := by
  have h := uninitList_split base 0 ns tot hne hsum htot
  simpa using h

/-- Permute the spatial tail beneath `ctx ∗ regsOwn rb`, elaborating `hk` first. -/
theorem reaches_perm_tail {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ regsOwn rb ∗ Q) post) (hperm : P ⊢ Q) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hperm)) hk

/-- Apply a bupd `hb : P ⊢ |==> Q` anywhere inside the spatial tail beneath `ctx ∗ regsOwn rb`,
inferring the residual frame `Rest` automatically via `sep_cancel; exact Entails.rfl`. -/
theorem reaches_bupd_in {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {Pre P Q Rest : SepProp} {post : BitVec 64 → SepProp}
    (hb : P ⊢ |==> Q) (hpre : Pre ⊢ P ∗ Rest)
    (hk : Reaches onExit pc (ctx ∗ regsOwn rb ∗ Q ∗ Rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ Pre) post :=
  Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hpre))
    (Reaches.bupd_left
      (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
        (Entails.trans (sepConj_mono_left Rest hb) (bupd_frame_r Q Rest))))
        (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _))) hk)

theorem reaches_unpack_call_exists {α : Type} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {sb : SepProp} {φ : α → Prop} {Q : α → SepProp}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ (x : α), φ x → Reaches onExit pc (ctx ∗ regsOwn rb ∗ sb ∗ Q x ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ sb ∗ (∃ₛ x, ⌜φ x⌝ ∗ Q x) ∗ R) post := by
  refine Reaches.mono_pre ?_ (Reaches.exists_left fun x => Reaches.pure_left (hk x))
  simp only [sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  apply sepExists_elim; intro x
  refine Entails.trans ?_ (sepExists_intro _ x); sep_perm

theorem reaches_unpack_call_exists2 {α β : Type} {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {ctx : SepProp} {rb : MachineRegs} {sb : SepProp}
    {φ : α → β → Prop} {Q : α → β → SepProp} {R : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ (a : α) (b : β), φ a b → Reaches onExit pc (ctx ∗ regsOwn rb ∗ sb ∗ Q a b ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ sb ∗ (∃ₛ (a : α) (b : β), ⌜φ a b⌝ ∗ Q a b) ∗ R) post := by
  refine Reaches.mono_pre ?_
    (Reaches.exists_left fun a => Reaches.exists_left fun b => Reaches.pure_left (hk a b))
  simp only [sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  apply sepExists_elim; intro a; apply sepExists_elim; intro b
  refine Entails.trans ?_ (sepExists_intro _ a)
  refine Entails.trans ?_ (sepExists_intro _ b); sep_perm

theorem reaches_pull_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {sb : SepProp} {φ : Prop} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hk : φ → Reaches onExit pc (ctx ∗ regsOwn rb ∗ sb ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ sb ∗ ⌜φ⌝ ∗ R) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

theorem reaches_with_post {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pre : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ (post' : BitVec 64 → SepProp), post' = post → Reaches onExit pc pre post') :
    Reaches onExit pc pre post :=
  hk post rfl

theorem reaches_ret_exact {onExit : ProcessOutcome → Prop}
    {rb r_out : MachineRegs} {stackNeed : Nat}
    {rest : SepProp} {Q : MachineRegs → SepProp}
    (hcs : CalleeSavedPreserved rb r_out) (hframe : rest ⊢ |==> Q r_out) :
    Reaches onExit rb.x30 (StackBelow rb.sp stackNeed ∗ regsOwn r_out ∗ rest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ Q rb') :=
  Reaches.ret rfl hcs (by sep_rw [hframe]; sep_frame)

@[expose] def simdCallee8 (r : MachineRegs) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  (r.simd.v8.truncate 64, r.simd.v9.truncate 64, r.simd.v10.truncate 64, r.simd.v11.truncate 64,
   r.simd.v12.truncate 64, r.simd.v13.truncate 64, r.simd.v14.truncate 64, r.simd.v15.truncate 64)

structure SimdEq (pre post : MachineRegs) : Prop where
  eq : simdCallee8 post = simdCallee8 pre := by exact Eq.refl _

theorem SimdEq.refl (a : MachineRegs) : SimdEq a a := ⟨rfl⟩

theorem SimdEq.trans_rfl {a b c : MachineRegs} (h1 : SimdEq a b)
    (he : simdCallee8 c = simdCallee8 b := by exact Eq.refl _) : SimdEq a c :=
  ⟨he.trans h1.eq⟩

theorem SimdEq.of_cs {a b : MachineRegs} (h : CalleeSavedPreserved a b) : SimdEq a b :=
  ⟨by unfold simdCallee8; rw [h.d8_eq, h.d9_eq, h.d10_eq, h.d11_eq, h.d12_eq, h.d13_eq, h.d14_eq, h.d15_eq]⟩

theorem SimdEq.step_cs {a b b' c : MachineRegs} (h1 : SimdEq a b) (hcs : CalleeSavedPreserved b' c)
    (he : simdCallee8 b' = simdCallee8 b := by exact Eq.refl _) : SimdEq a c :=
  ⟨(SimdEq.of_cs hcs).eq.trans (he.trans h1.eq)⟩

theorem SimdEq.step_simd {a b b' c : MachineRegs} (h1 : SimdEq a b) (h2 : SimdEq b' c)
    (he : simdCallee8 b' = simdCallee8 b := by exact Eq.refl _) : SimdEq a c :=
  ⟨h2.eq.trans (he.trans h1.eq)⟩

structure GprSpEq (pre post : MachineRegs) : Prop where
  (x19_eq : post.x19 = pre.x19 := by exact Eq.refl _) (x20_eq : post.x20 = pre.x20 := by exact Eq.refl _)
  (x21_eq : post.x21 = pre.x21 := by exact Eq.refl _) (x22_eq : post.x22 = pre.x22 := by exact Eq.refl _)
  (x23_eq : post.x23 = pre.x23 := by exact Eq.refl _) (x24_eq : post.x24 = pre.x24 := by exact Eq.refl _)
  (x25_eq : post.x25 = pre.x25 := by exact Eq.refl _) (x26_eq : post.x26 = pre.x26 := by exact Eq.refl _)
  (x27_eq : post.x27 = pre.x27 := by exact Eq.refl _) (x28_eq : post.x28 = pre.x28 := by exact Eq.refl _)
  (x29_eq : post.x29 = pre.x29 := by exact Eq.refl _) (sp_eq  : post.sp  = pre.sp  := by exact Eq.refl _)

theorem calleeSaved_of_gpr_simd {pre r_out : MachineRegs}
    (hg : GprSpEq pre r_out) (hs : SimdEq pre r_out) : CalleeSavedPreserved pre r_out := by
  have heq := hs.eq; unfold simdCallee8 at heq
  injection heq with h8 ht1; injection ht1 with h9 ht2; injection ht2 with h10 ht3
  injection ht3 with h11 ht4; injection ht4 with h12 ht5; injection ht5 with h13 ht6
  injection ht6 with h14 h15
  exact { x19_eq := hg.x19_eq, x20_eq := hg.x20_eq, x21_eq := hg.x21_eq, x22_eq := hg.x22_eq,
          x23_eq := hg.x23_eq, x24_eq := hg.x24_eq, x25_eq := hg.x25_eq, x26_eq := hg.x26_eq,
          x27_eq := hg.x27_eq, x28_eq := hg.x28_eq, x29_eq := hg.x29_eq, sp_eq := hg.sp_eq,
          d8_eq := h8, d9_eq := h9, d10_eq := h10, d11_eq := h11,
          d12_eq := h12, d13_eq := h13, d14_eq := h14, d15_eq := h15 }

/-! ## 2. `PolyDecoder.new 1152` (`ekDec`) & Pure Non-Panic Inversion -/

@[expose] def ekDec : PolyDecoder :=
  { ptsNeeded := 576, pts := List.replicate 16 SortedSetPt.new, isComplete := false }

theorem polyDecoder_new_1152 : PolyDecoder.new ENCAPSULATION_KEY_SIZE = .ok (.ok ekDec) := rfl

theorem ekDec_wf : DecoderRecvWf ekDec :=
  ⟨fun _ hs => by rw [ekDec, List.mem_replicate] at hs; rcases hs with ⟨_, rfl⟩; exact List.Pairwise.nil, by decide⟩

theorem recv_hdr_chunk_nonpanic {F : ShaCompress}
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (hpan : !(self.recv_hdr_chunk ep chunk).isPanic) :
    ep = self.uc.epoch ∧ ∃ (dec' : PolyDecoder) (optMsg : Option (List (BitVec 8))),
      self.receiving_hdr.addChunk chunk = .ok dec' ∧ dec'.decodedMessage = .ok optMsg := by
  unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.recv_hdr_chunk at hpan
  by_cases hep : ep != self.uc.epoch
  · simp [hep, StatesResult.isPanic, CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hpan
  · refine ⟨by simpa [bne_iff_ne] using hep, ?_⟩
    simp only [hep, Bool.false_eq_true, ↓reduceIte, spqrPolyApi] at hpan
    cases hadd : self.receiving_hdr.addChunk chunk with
    | error _ =>
      simp [hadd, Except.mapError, StatesResult.ofPanic, Bind.bind, Except.bind,
        StatesResult.isPanic, CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hpan
    | ok dec' =>
      cases hdec : dec'.decodedMessage with
      | error _ =>
        simp [hadd, hdec, Except.mapError, StatesResult.ofPanic, Bind.bind, Except.bind,
          StatesResult.isPanic, CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hpan
      | ok optMsg => exact ⟨dec', optMsg, rfl, hdec⟩

theorem recv_hdr_chunk_eq_stillReceiving {F : ShaCompress}
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (dec' : PolyDecoder)
    (hep : ep = self.uc.epoch) (hadd : self.receiving_hdr.addChunk chunk = .ok dec')
    (hdec : dec'.decodedMessage = .ok none) :
    self.recv_hdr_chunk ep chunk = .ok (.stillReceiving { uc := self.uc, receiving_hdr := dec' }) := by
  subst hep
  unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.recv_hdr_chunk
  simp [spqrPolyApi, hadd, hdec, Except.mapError, StatesResult.ofPanic, Bind.bind, Except.bind]

theorem recv_hdr_chunk_some_props {F : ShaCompress}
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (dec' : PolyDecoder) (hdrFull : List (BitVec 8))
    (hpan : !(self.recv_hdr_chunk ep chunk).isPanic) (hep : ep = self.uc.epoch)
    (hadd : self.receiving_hdr.addChunk chunk = .ok dec')
    (hpts : dec'.ptsNeeded = self.receiving_hdr.ptsNeeded)
    (hdec : dec'.decodedMessage = .ok (some hdrFull)) :
    let hdr := hdrFull.take 64
    let mac := hdrFull.drop 64
    let cmac := (hmacWith F self.uc.auth.macKey (Authenticator.hdrLabel ++ toBEBytes 8 ep ++ hdr)).take 32
    hdrFull.length = 2 * self.receiving_hdr.ptsNeeded ∧ 64 ≤ hdrFull.length ∧ hdrFull.length ≤ 96 ∧
      mac.length = hdrFull.length - 64 ∧ mac.length ≤ 32 ∧ hdr.length = 64 ∧
      hdrFull = hdr ++ mac ∧ self.uc.auth.macKey.length < 2 ^ 32 ∧
      (compare_prefix mac cmac = 0#8 →
        self.recv_hdr_chunk ep chunk = .ok (.done { uc := { epoch := self.uc.epoch, auth := self.uc.auth, hdr := hdr }, receiving_ek := ekDec })) ∧
      (compare_prefix mac cmac ≠ 0#8 →
        self.recv_hdr_chunk ep chunk = .error (.err .macVerifyFailed)) := by
  subst hep; dsimp only
  have hlen_full : hdrFull.length = 2 * self.receiving_hdr.ptsNeeded := by
    rw [← hpts]; exact decodedMessage_some_length hdec
  unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.recv_hdr_chunk at hpan ⊢
  have hbne : (self.uc.epoch != self.uc.epoch) = false := bne_self_eq_false _
  have hadd_api : spqrPolyApi.add_chunk self.receiving_hdr chunk = .ok dec' := by simp [spqrPolyApi, hadd, Except.mapError]
  have hdec_api : spqrPolyApi.decoded_message dec' = .ok (some hdrFull) := by simp [spqrPolyApi, hdec, Except.mapError]
  have hnew_api : spqrPolyApi.decoder_new ENCAPSULATION_KEY_SIZE = .ok (.ok ekDec) := by simp [spqrPolyApi, polyDecoder_new_1152, Except.mapError]
  simp only [hbne, Bool.false_eq_true, ↓reduceIte, hadd_api, hdec_api, hnew_api, HEADER_SIZE,
    StatesResult.ofPanic, Bind.bind, Except.bind] at hpan ⊢
  by_cases hlt64 : hdrFull.length < 64
  · simp [hlt64, StatesResult.isPanic, CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hpan
  · simp only [hlt64, ↓reduceIte] at hpan ⊢
    have hge64 : 64 ≤ hdrFull.length := by omega
    unfold CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.recv_header at hpan ⊢
    simp only [hbne, Bool.false_eq_true, ↓reduceIte, spqrAuthApi, Authenticator.verifyHdrError,
      Authenticator.verifyHdr, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map] at hpan ⊢
    cases hmac_call : self.uc.auth.macHdr F self.uc.epoch (hdrFull.take 64) with
    | error _ => simp only [hmac_call, StatesResult.ofPanic, StatesResult.isPanic, CryptoVerification.LibsignalSpqrV1.StatesError.isPanic, Bool.not_true] at hpan; cases hpan
    | ok macTag =>
      simp only [hmac_call] at hpan ⊢
      have ⟨hmk, htag_eq⟩ : self.uc.auth.macKey.length < 2 ^ 32 ∧
          macTag = (hmacWith F self.uc.auth.macKey (Authenticator.hdrLabel ++ toBEBytes 8 self.uc.epoch ++ hdrFull.take 64)).take 32 := by
        unfold Authenticator.macHdr Authenticator.macHdrUnchecked Authenticator.macSize at hmac_call
        dsimp only at hmac_call
        by_cases hc : self.uc.auth.macKey.length < 2 ^ 32 ∧ (Authenticator.hdrLabel ++ toBEBytes 8 self.uc.epoch ++ hdrFull.take 64).length < 2 ^ 32
        · simp only [hc.1, hc.2, and_self, ↓reduceIte] at hmac_call; injection hmac_call with heq; exact ⟨hc.1, heq.symm⟩
        · simp only [hc, ↓reduceIte] at hmac_call; cases hmac_call
      cases hcmp_call : CryptoVerification.LibsignalSpqrV1.compare (hdrFull.drop 64) macTag with
      | error _ => simp only [hcmp_call, StatesResult.ofPanic, StatesResult.isPanic, CryptoVerification.LibsignalSpqrV1.StatesError.isPanic, Bool.not_true] at hpan; cases hpan
      | ok c =>
        have htag_len : macTag.length = 32 := by rw [htag_eq]; simp [CryptoVerification.LibsignalSpqrV1.length_hmacWith]
        have ⟨hmle, hc_eq⟩ : (hdrFull.drop 64).length ≤ macTag.length ∧ c = compare_prefix (hdrFull.drop 64) macTag := by
          unfold CryptoVerification.LibsignalSpqrV1.compare at hcmp_call
          by_cases hm : (hdrFull.drop 64).length ≤ macTag.length
          · simp only [hm, ↓reduceIte] at hcmp_call; injection hcmp_call with heq; exact ⟨hm, heq.symm⟩
          · simp only [hm, ↓reduceIte] at hcmp_call; cases hcmp_call
        have hmac_len : (hdrFull.drop 64).length = hdrFull.length - 64 := List.length_drop
        simp only [StatesResult.ofPanic]; subst htag_eq hc_eq
        refine ⟨hlen_full, hge64, by omega, hmac_len, by omega, List.length_take_of_le hge64,
          (List.take_append_drop 64 hdrFull).symm, hmk, ?_, ?_⟩
        · intro heq0; simp only [bne_eq_false_iff_eq.mpr heq0, Bool.false_eq_true, ↓reduceIte, Except.mapError]
        · intro hne0; simp only [bne_iff_ne.mpr hne0, ↓reduceIte, Except.mapError, CryptoVerification.LibsignalSpqrV1.AuthError.toError]

/-! ## 3. Constant-Time `xorOrBytes`, `reduceOr64`, & Byte-Slice Bridges -/

@[expose] def xorOrBytes (lhs rhs : List (BitVec 8)) (acc : BitVec 8) : BitVec 8 :=
  (lhs.zip rhs).foldl (fun r (a, b) => r ||| (a ^^^ b)) acc

theorem compare_prefix_eq_xorOrBytes (lhs rhs : List (BitVec 8)) :
    compare_prefix lhs rhs = isNonZero (xorOrBytes lhs rhs 0#8) := rfl

@[simp] theorem xorOrBytes_nil_left (rhs : List (BitVec 8)) (acc : BitVec 8) : xorOrBytes [] rhs acc = acc := rfl
@[simp] theorem xorOrBytes_cons (a : BitVec 8) (xs : List (BitVec 8)) (b : BitVec 8) (ys : List (BitVec 8)) (acc : BitVec 8) :
    xorOrBytes (a :: xs) (b :: ys) acc = xorOrBytes xs ys (acc ||| (a ^^^ b)) := rfl

theorem xorOrBytes_acc_or (lhs rhs : List (BitVec 8)) (u v : BitVec 8) :
    xorOrBytes lhs rhs (u ||| v) = u ||| xorOrBytes lhs rhs v := by
  induction lhs generalizing rhs v with
  | nil => simp [xorOrBytes]
  | cons a xs ih =>
    cases rhs with
    | nil => simp [xorOrBytes]
    | cons b ys => rw [xorOrBytes_cons, xorOrBytes_cons, BitVec.or_assoc]; exact ih ys (v ||| (a ^^^ b))

theorem xorOrBytes_append {xs1 xs2 ys1 ys2 : List (BitVec 8)} (acc : BitVec 8) (hlen : xs1.length = ys1.length) :
    xorOrBytes (xs1 ++ xs2) (ys1 ++ ys2) acc = xorOrBytes xs2 ys2 (xorOrBytes xs1 ys1 acc) := by
  unfold xorOrBytes; rw [List.zip_append hlen, List.foldl_append]

@[expose] def reduceOr64 (w : BitVec 64) : BitVec 8 :=
  let s32 := w ||| (w >>> 32); let s16 := s32 ||| (s32 >>> 16)
  ((s16.truncate 32) ||| ((s16 >>> 8).truncate 32)).truncate 8

@[simp] theorem reduceOr64_zero : reduceOr64 0#64 = 0#8 := by decide

theorem reduceOr64_def_zext (w : BitVec 64) :
    (let s32 := w ||| (w >>> 32)
     let s16 := s32 ||| (s32 >>> 16)
     (((s16.truncate 32) ||| ((s16 >>> 8).truncate 32)).zeroExtend 64)).truncate 8 =
      reduceOr64 w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [reduceOr64, BitVec.truncate_eq_setWidth,
    BitVec.getLsbD_setWidth, hi, show i < 64 by omega, decide_true, Bool.true_and]

private theorem bitvec_or4_swap {n : Nat} (a b c d : BitVec n) : (a ||| b) ||| (c ||| d) = (a ||| c) ||| (b ||| d) := by
  rw [BitVec.or_assoc, ← BitVec.or_assoc b c d, BitVec.or_comm b c, BitVec.or_assoc c b d, ← BitVec.or_assoc a c (b ||| d)]

theorem reduceOr64_or (u v : BitVec 64) : reduceOr64 (u ||| v) = reduceOr64 u ||| reduceOr64 v := by
  have hs32 : (u ||| v) ||| ((u ||| v) >>> 32) = (u ||| (u >>> 32)) ||| (v ||| (v >>> 32)) := by rw [BitVec.ushiftRight_or_distrib, bitvec_or4_swap]
  have hs16 : ∀ a b : BitVec 64, (a ||| b) ||| ((a ||| b) >>> 16) = (a ||| (a >>> 16)) ||| (b ||| (b >>> 16)) := fun _ _ => by rw [BitVec.ushiftRight_or_distrib, bitvec_or4_swap]
  dsimp only [reduceOr64]; rw [hs32, hs16]
  simp only [BitVec.ushiftRight_or_distrib, BitVec.truncate_eq_setWidth, BitVec.setWidth_or]; exact bitvec_or4_swap _ _ _ _

private theorem list_len8_expand {bs : List (BitVec 8)} (h : bs.length = 8) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7, bs = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    first | exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ | cases h

theorem reduceOr64_xor_word64 {xs ys : List (BitVec 8)} (hx : xs.length = 8) (hy : ys.length = 8) :
    reduceOr64 (word64OfBytesLE ys 0 ^^^ word64OfBytesLE xs 0) = xorOrBytes xs ys 0#8 := by
  rcases list_len8_expand hx with ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩
  rcases list_len8_expand hy with ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [reduceOr64, word64OfBytesLE, word32OfBytesLE, xorOrBytes, List.zip_cons_cons,
      List.zip_nil_right, List.foldl_cons, List.foldl_nil, List.getD_cons_zero, List.getD_cons_succ,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
      BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_zero]
    simp (config := { decide := true }) only [↓reduceIte, Bool.false_or]
    rw [Bool.xor_comm (b0.getLsbD _), Bool.xor_comm (b1.getLsbD _), Bool.xor_comm (b2.getLsbD _),
        Bool.xor_comm (b3.getLsbD _), Bool.xor_comm (b4.getLsbD _), Bool.xor_comm (b5.getLsbD _),
        Bool.xor_comm (b6.getLsbD _), Bool.xor_comm (b7.getLsbD _)]
    generalize (a0.getLsbD _ ^^ b0.getLsbD _) = x0, (a1.getLsbD _ ^^ b1.getLsbD _) = x1,
      (a2.getLsbD _ ^^ b2.getLsbD _) = x2, (a3.getLsbD _ ^^ b3.getLsbD _) = x3,
      (a4.getLsbD _ ^^ b4.getLsbD _) = x4, (a5.getLsbD _ ^^ b5.getLsbD _) = x5,
      (a6.getLsbD _ ^^ b6.getLsbD _) = x6, (a7.getLsbD _ ^^ b7.getLsbD _) = x7
    revert x0 x1 x2 x3 x4 x5 x6 x7; decide

private theorem ext16b_eight_lo64 (v : BitVec 128) :
    ((((v ++ v : BitVec 256) >>> 64).truncate 128).truncate 64) = v.extractLsb' 64 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi, show i < 128 by omega,
    show 64 + i < 128 by omega, decide_true, ↓reduceIte, Bool.true_and]

private theorem word128_lo_eq {bs : List (BitVec 8)} (h : bs.length = 16) :
    (word128OfBytesLE bs 0).truncate 64 = word64OfBytesLE (bs.take 8) 0 := by
  have he : (word128OfBytesLE bs 0).truncate 64 = (word128OfBytesLE bs 0).extractLsb' 0 64 := rfl
  rw [he, ← AtomSep.Pure.word64OfBytesLE_leBytes128_lo (word128OfBytesLE bs 0),
      leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  rcases list_len8_expand (by simp [h] : (bs.take 8).length = 8) with ⟨a0, a1, a2, a3, a4, a5, a6, a7, heq⟩
  conv_lhs => rw [← List.take_append_drop 8 bs, heq]
  rw [heq]; rfl

private theorem word128_hi_eq {bs : List (BitVec 8)} (h : bs.length = 16) :
    (word128OfBytesLE bs 0).extractLsb' 64 64 = word64OfBytesLE (bs.drop 8) 0 := by
  rw [← AtomSep.Pure.word64OfBytesLE_leBytes128_hi (word128OfBytesLE bs 0),
      leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  rcases list_len8_expand (by simp [h] : (bs.take 8).length = 8) with ⟨a0, a1, a2, a3, a4, a5, a6, a7, heq⟩
  conv_lhs => rw [← List.take_append_drop 8 bs, heq]
  rfl

theorem word128_xor_lo_hi {xs ys : List (BitVec 8)} (hx : xs.length = 16) (hy : ys.length = 16) :
    let v := word128OfBytesLE ys 0 ^^^ word128OfBytesLE xs 0
    reduceOr64 (v.truncate 64 ||| v.extractLsb' 64 64) = xorOrBytes xs ys 0#8 := by
  intro v
  have hlo : v.truncate 64 = word64OfBytesLE (ys.take 8) 0 ^^^ word64OfBytesLE (xs.take 8) 0 := by
    have ht : v.truncate 64 = (word128OfBytesLE ys 0).truncate 64 ^^^ (word128OfBytesLE xs 0).truncate 64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [v, BitVec.truncate_eq_setWidth, hi]
    rw [ht, word128_lo_eq hy, word128_lo_eq hx]
  have hhi : v.extractLsb' 64 64 = word64OfBytesLE (ys.drop 8) 0 ^^^ word64OfBytesLE (xs.drop 8) 0 := by
    have he : v.extractLsb' 64 64 = (word128OfBytesLE ys 0).extractLsb' 64 64 ^^^ (word128OfBytesLE xs 0).extractLsb' 64 64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [v, hi]
    rw [he, word128_hi_eq hy, word128_hi_eq hx]
  rw [hlo, hhi, reduceOr64_or, reduceOr64_xor_word64 (by simp [hx]) (by simp [hy]),
      reduceOr64_xor_word64 (by simp [hx]) (by simp [hy])]
  conv_rhs => rw [← List.take_append_drop 8 xs, ← List.take_append_drop 8 ys]
  rw [xorOrBytes_append 0#8 (by simp [hx, hy]), ← xorOrBytes_acc_or, BitVec.or_zero]

theorem leBytes64_rev64_eq_toBEBytes8 (x : BitVec 64) : leBytes64 (rev64 x) = toBEBytes 8 x := by
  have hb : ∀ k : Nat, k < 8 → (rev64 x).extractLsb' (8 * k) 8 = x.extractLsb' (8 * (7 - k)) 8 := by
    intro k hk; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp (config := { decide := true }) only [rev64, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; rfl)
  dsimp only [leBytes64, toBEBytes]
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.sub_zero]
  exact congrArg₂ List.cons (hb 0 (by omega)) (congrArg₂ List.cons (hb 1 (by omega))
    (congrArg₂ List.cons (hb 2 (by omega)) (congrArg₂ List.cons (hb 3 (by omega))
    (congrArg₂ List.cons (hb 4 (by omega)) (congrArg₂ List.cons (hb 5 (by omega))
    (congrArg₂ List.cons (hb 6 (by omega)) (congrArg₂ List.cons (hb 7 (by omega)) rfl)))))))

theorem align16_orr_nine {p : BitVec 64} (h : p.toNat % 16 = 0) : p ||| 9#64 = p + 9#64 := by
  have hlo : p &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and]
    change p.toNat &&& 15 = 0; rw [Nat.and_two_pow_sub_one_eq_mod p.toNat 4]; exact h
  have hdisj : p &&& 9#64 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h4 : i < 4
    · have hb := congrArg (fun x => x.getLsbD i) hlo
      have h15 : (15#64).getLsbD i = true := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, h15, Bool.and_true] at hb; simp [hb]
    · have hdiv : 9 / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 9 < 2 ^ 4)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ i)))
      have h9 : (9#64).getLsbD i = false := by simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      simp [h9]
  exact (BitVec.add_eq_or_of_and_eq_zero p 9#64 hdisj).symm

theorem getElem_readSlice {bs : List (BitVec 8)} {off len i : Nat} (h : off + len ≤ bs.length) (hi : i < len) :
    (readSlice bs off len)[i]'(by rw [readSlice_length h]; exact hi) = bs[off + i]'(by omega) := by
  simp only [readSlice, List.getElem_take, List.getElem_drop]

theorem getElem_writeSlice {bs patch : List (BitVec 8)} {off i : Nat} (hw : off + patch.length ≤ bs.length) (hi : i < bs.length) :
    (writeSlice bs off patch)[i]'(by rw [writeSlice_length hw]; exact hi) =
      if _ : i < off then bs[i] else if _ : i < off + patch.length then patch[i - off]'(by omega) else bs[i] := by
  apply Option.some.inj; rw [← List.getElem?_eq_getElem]
  have ht : (bs.take off).length = off := List.length_take_of_le (by omega)
  unfold writeSlice; rw [List.append_assoc, List.getElem?_append]
  by_cases h1 : i < off
  · simp only [show i < (bs.take off).length by omega, h1, ↓reduceIte, ↓reduceDIte, List.getElem?_take_of_lt h1, List.getElem?_eq_getElem hi]
  · rw [ht, List.getElem?_append]; simp only [h1, ↓reduceIte, ↓reduceDIte]
    by_cases h2 : i < off + patch.length
    · simp only [show i - off < patch.length by omega, h2, ↓reduceIte, ↓reduceDIte]
      exact List.getElem?_eq_getElem (by omega)
    · simp only [show ¬i - off < patch.length by omega, h2, ↓reduceIte, ↓reduceDIte, List.getElem?_drop,
        show off + patch.length + (i - off - patch.length) = i by omega, List.getElem?_eq_getElem hi]

theorem leBytes64_word64_readSlice8 {bs : List (BitVec 8)} {off : Nat} (h : off + 8 ≤ bs.length) :
    leBytes64 (word64OfBytesLE (readSlice bs off 8) 0) = readSlice bs off 8 := by
  have hl := readSlice_length h
  rw [leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

theorem leBytes128_word128_readSlice16 {bs : List (BitVec 8)} {off : Nat} (h : off + 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (readSlice bs off 16) 0) = readSlice bs off 16 := by
  have hl := readSlice_length h
  rw [leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

theorem byte_zext_trunc_readSlice1 {bs : List (BitVec 8)} {off : Nat} (h : off + 1 ≤ bs.length) :
    [((((readSlice bs off 1).getD 0 0#8).zeroExtend 64).truncate 8)] = readSlice bs off 1 := by
  have hl := readSlice_length h
  rcases h1 : readSlice bs off 1 with _ | ⟨b, _ | _⟩ <;> simp [h1] at hl ⊢

theorem done_auth_shuffle_eq {authBs dstBs : List (BitVec 8)} (ha : authBs.length = 48) (hd : dstBs.length = 48) :
    writeSlice (writeSlice (writeSlice (writeSlice (writeSlice dstBs 0 (readSlice authBs 0 8))
      32 (readSlice authBs 32 16)) 8 (readSlice authBs 8 1)) 9 (readSlice authBs 9 16))
      24 (readSlice authBs 24 8) = authBs := by
  have hr0 : (readSlice authBs 0 8).length = 8 := readSlice_length (by omega)
  have hr32 : (readSlice authBs 32 16).length = 16 := readSlice_length (by omega)
  have hr8 : (readSlice authBs 8 1).length = 1 := readSlice_length (by omega)
  have hr9 : (readSlice authBs 9 16).length = 16 := readSlice_length (by omega)
  have hr24 : (readSlice authBs 24 8).length = 8 := readSlice_length (by omega)
  set d1 := writeSlice dstBs 0 (readSlice authBs 0 8); have hl1 : d1.length = 48 := ws_len hd (by omega)
  set d2 := writeSlice d1 32 (readSlice authBs 32 16); have hl2 : d2.length = 48 := ws_len hl1 (by omega)
  set d3 := writeSlice d2 8 (readSlice authBs 8 1); have hl3 : d3.length = 48 := ws_len hl2 (by omega)
  set d4 := writeSlice d3 9 (readSlice authBs 9 16); have hl4 : d4.length = 48 := ws_len hl3 (by omega)
  refine List.ext_getElem (by rw [writeSlice_length (by omega), hl4, ha]) fun i hi _ => ?_
  have hi48 : i < 48 := by omega
  rw [getElem_writeSlice (by omega) (by omega)]
  by_cases h24 : i < 24
  · simp only [h24, ↓reduceDIte]; dsimp only [d4]; rw [getElem_writeSlice (by omega) (by omega)]
    by_cases h9 : i < 9
    · simp only [h9, ↓reduceDIte]; dsimp only [d3]; rw [getElem_writeSlice (by omega) (by omega)]
      by_cases h8 : i < 8
      · simp only [h8, ↓reduceDIte]; dsimp only [d2]; rw [getElem_writeSlice (by omega) (by omega)]
        simp only [show i < 32 by omega, ↓reduceDIte]; dsimp only [d1]; rw [getElem_writeSlice (by omega) (by omega)]
        simp only [show ¬i < 0 by omega, show i < 0 + (readSlice authBs 0 8).length by omega, ↓reduceDIte]
        rw [getElem_readSlice (by omega) (by omega)]; congr 1; omega
      · simp only [h8, show i < 8 + (readSlice authBs 8 1).length by omega, ↓reduceDIte]
        rw [getElem_readSlice (by omega) (by omega)]; congr 1; omega
    · simp only [h9, show i < 9 + (readSlice authBs 9 16).length by omega, ↓reduceDIte]
      rw [getElem_readSlice (by omega) (by omega)]; congr 1; omega
  · simp only [h24, ↓reduceDIte]
    by_cases h32 : i < 32
    · simp only [show i < 24 + (readSlice authBs 24 8).length by omega, ↓reduceDIte]
      rw [getElem_readSlice (by omega) (by omega)]; congr 1; omega
    · simp only [show ¬i < 24 + (readSlice authBs 24 8).length by omega, ↓reduceDIte]
      dsimp only [d4]; rw [getElem_writeSlice (by omega) (by omega)]
      simp only [show ¬i < 9 by omega, show ¬i < 9 + (readSlice authBs 9 16).length by omega, ↓reduceDIte]
      dsimp only [d3]; rw [getElem_writeSlice (by omega) (by omega)]
      simp only [show ¬i < 8 by omega, show ¬i < 8 + (readSlice authBs 8 1).length by omega, ↓reduceDIte]
      dsimp only [d2]; rw [getElem_writeSlice (by omega) (by omega)]
      simp only [h32, show i < 32 + (readSlice authBs 32 16).length by omega, ↓reduceDIte]
      rw [getElem_readSlice (by omega) (by omega)]; congr 1; omega

/-! ## 4. `ekDecBytes`, `SpqrErrorOwn`, `vecHdrBytes`, & Stack Frame Layouts -/

@[expose] def ekDecBucketBytes : List (BitVec 8) := leBytes64 0#64 ++ leBytes64 2#64 ++ leBytes64 0#64
@[expose] def ekDecBytes (pad7 : List (BitVec 8)) : List (BitVec 8) :=
  (List.replicate 16 ekDecBucketBytes).flatten ++ leBytes64 576#64 ++ [0#8] ++ pad7

theorem ekDecBucketBytes_length : ekDecBucketBytes.length = 24 := rfl
theorem ekDecBuckets_length : (List.replicate 16 ekDecBucketBytes).flatten.length = 384 := by simp [ekDecBucketBytes_length]
theorem ekDecBytes_length {pad7 : List (BitVec 8)} (hp : pad7.length = 7) : (ekDecBytes pad7).length = 400 := by
  rw [ekDecBytes, List.length_append, List.length_append, List.length_append, ekDecBuckets_length, hp]; rfl

theorem ekDecBytes_head_split {pad7 : List (BitVec 8)} :
    leBytes64 0#64 ++ ([2#8] ++ (ekDecBytes pad7).drop 9) = ekDecBytes pad7 := by
  have hbkt : leBytes64 0#64 ++ ([2#8] ++ ekDecBucketBytes.drop 9) = ekDecBucketBytes := rfl
  have h16 : (List.replicate 16 ekDecBucketBytes).flatten = ekDecBucketBytes ++ (List.replicate 15 ekDecBucketBytes).flatten := rfl
  unfold ekDecBytes
  have hdrop : ((List.replicate 16 ekDecBucketBytes).flatten ++ leBytes64 576#64 ++ [0#8] ++ pad7).drop 9 =
      (List.replicate 16 ekDecBucketBytes).flatten.drop 9 ++ leBytes64 576#64 ++ [0#8] ++ pad7 := by
    rw [List.append_assoc, List.append_assoc, List.drop_append_of_le_length (by rw [ekDecBuckets_length]; omega), ← List.append_assoc, ← List.append_assoc]
  rw [hdrop, h16, List.drop_append_of_le_length (by rw [ekDecBucketBytes_length]; omega)]
  have hassoc : leBytes64 0#64 ++ ([2#8] ++ ((ekDecBucketBytes.drop 9 ++ (List.replicate 15 ekDecBucketBytes).flatten) ++ leBytes64 576#64 ++ [0#8] ++ pad7)) =
      (leBytes64 0#64 ++ ([2#8] ++ ekDecBucketBytes.drop 9)) ++ (List.replicate 15 ekDecBucketBytes).flatten ++ leBytes64 576#64 ++ [0#8] ++ pad7 := by
    simp only [List.append_assoc]
  rw [hassoc, hbkt]

theorem ptsTo_ekDecBucket_entails_sortedSetPtOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (hbnd : ptr.toNat + 24 ≤ 2 ^ 64) :
    ptsTo ptr .full ekDecBucketBytes ⊢ SortedSetPtOwn block ptr .full SortedSetPt.new := by
  unfold SortedSetPtOwn SpqrFlatVecOwn SortedSetPt.new LibsignalBinary.Proofs.Spqr.Defs.ptListLeBytes
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 2#64)
  simp only [List.flatMap_nil, List.length_nil, Nat.zero_div, Nat.zero_mul, ↓reduceIte]
  refine Entails.trans ?_ (pure_intro_left ⟨hbnd, trivial, Nat.le_refl 0, by decide, by decide, by decide, by decide, by decide⟩)
  unfold ekDecBucketBytes ptsToU64
  rw [List.append_assoc, ptsTo_append (by decide), ptsTo_append (by decide)]
  change (ptsTo ptr .full (leBytes64 0#64) ∗ (ptsTo (ptr + 8#64) .full (leBytes64 2#64) ∗ ptsTo ((ptr + 8#64) + 8#64) .full (leBytes64 0#64))) ⊢ _
  simp only [BitVec.add_assoc]; sep_cancel

theorem ptsTo_ekDecBuckets_entails_sortedSetSliceOwn (block : BitVec 64 → Nat → SepProp) :
    ∀ (n : Nat) (ptr : BitVec 64), ptr.toNat + 24 * n ≤ 2 ^ 64 →
      ptsTo ptr .full (List.replicate n ekDecBucketBytes).flatten ⊢ SortedSetSliceOwn block ptr .full (List.replicate n SortedSetPt.new)
  | 0, _, _ => by simp only [List.replicate_zero, List.flatten_nil, SortedSetSliceOwn, ptsTo_nil]; exact Entails.rfl
  | n + 1, ptr, hbnd => by
    simp only [List.replicate_succ, List.flatten_cons, SortedSetSliceOwn]
    have htail : (List.replicate n ekDecBucketBytes).flatten.length = 24 * n := by
      rw [List.length_flatten, List.map_replicate, List.sum_replicate_nat, ekDecBucketBytes_length, Nat.mul_comm]
    rw [ptsTo_append (by rw [ekDecBucketBytes_length, htail]; omega)]
    exact sepConj_mono (ptsTo_ekDecBucket_entails_sortedSetPtOwn block ptr (by omega))
      (ptsTo_ekDecBuckets_entails_sortedSetSliceOwn block n (ptr + 24#64) (add_ofNat_bound (n1 := 24) (n2 := 24 * n) (by omega)))

theorem ptsTo_ekDecBytes_entails_polyDecoderOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) {pad7 : List (BitVec 8)} (hbnd : ptr.toNat + 0x190 ≤ 2 ^ 64) (hpad : pad7.length = 7) :
    ptsTo ptr .full (ekDecBytes pad7) ⊢ PolyDecoderOwn block ptr .full ekDec := by
  unfold PolyDecoderOwn ekDec
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  dsimp only [Bool.false_eq_true, ↓reduceIte]
  refine Entails.trans ?_ (pure_intro_left ⟨hbnd, by simp, by decide, hpad⟩)
  unfold ekDecBytes ptsToU64 ptsToU8
  rw [List.append_assoc, List.append_assoc,
      ptsTo_append (by rw [ekDecBuckets_length, List.length_append, List.length_append, leBytes64_len, List.length_singleton, hpad]; omega),
      ekDecBuckets_length,
      ptsTo_append (by rw [List.length_append, leBytes64_len, List.length_singleton, hpad]; omega),
      ptsTo_append (by rw [List.length_singleton, hpad]; omega)]
  change (ptsTo ptr .full (List.replicate 16 ekDecBucketBytes).flatten ∗
    (ptsTo (ptr + 0x180#64) .full (leBytes64 576#64) ∗
      (ptsTo ((ptr + 0x180#64) + 8#64) .full [0#8] ∗ ptsTo (((ptr + 0x180#64) + 8#64) + 1#64) .full pad7))) ⊢ _
  simp only [BitVec.add_assoc]
  refine Entails.trans (sepConj_mono (ptsTo_ekDecBuckets_entails_sortedSetSliceOwn block 16 ptr (by omega)) Entails.rfl) ?_
  sep_perm

theorem ptsTo_macErr_entails_spqrErrorOwn (ptr : BitVec 64) {bs : List (BitVec 8)}
    (hbnd : ptr.toNat + 0x18 ≤ 2 ^ 64) (hlen : bs.length = 24) (hb0 : bs[0]? = some 3#8) :
    ptsTo ptr .full bs ⊢ SpqrErrorOwn ptr .full .macVerifyFailed := by
  unfold SpqrErrorOwn
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine Entails.trans ?_ (pure_intro_left ⟨hbnd, ⟨hlen, hb0, trivial⟩⟩)
  change ptsTo ptr .full bs ⊢ ptsTo ptr .full bs ∗ emp; sep_cancel

@[expose] def vecHdrBytes (cap : Nat) (ptr : BitVec 64) (len : Nat) : List (BitVec 8) :=
  leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 ptr ++ leBytes64 (BitVec.ofNat 64 len)

theorem vecHdrBytes_length (cap : Nat) (ptr : BitVec 64) (len : Nat) : (vecHdrBytes cap ptr len).length = 24 := rfl

@[expose] def SpqrByteVecBufOwn (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  if cap = 0 then emp
  else ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap

@[expose] def NoHdrExitStackOwn (sp0 : BitVec 64) : SepProp :=
  ptsToUninit (sp0 + 0x8#64) 8 ∗ ptsToUninit (sp0 + 0x10#64) 8 ∗ ptsToUninit (sp0 + 0x20#64) 48 ∗
  ptsToUninit (sp0 + 0x58#64) 0x190 ∗ ptsToUninit (sp0 + 0x200#64) 0x190 ∗ ptsToUninit (sp0 + 0x390#64) 0x50

theorem ptsTo_vecHdrBytes (hdrPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bufPtr : BitVec 64) (len : Nat) :
    ptsTo hdrPtr dq (vecHdrBytes cap bufPtr len) =
      (ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗ ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 len)) := by
  unfold vecHdrBytes ptsToU64
  rw [List.append_assoc, ptsTo_append (by simp), ptsTo_append (by simp)]
  change (ptsTo hdrPtr dq (leBytes64 (BitVec.ofNat 64 cap)) ∗ (ptsTo (hdrPtr + 8#64) dq (leBytes64 bufPtr) ∗ ptsTo ((hdrPtr + 8#64) + 8#64) dq (leBytes64 (BitVec.ofNat 64 len)))) = _
  simp only [BitVec.add_assoc]; rfl

theorem spqrByteVecOwn_unpack (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block hdrPtr .full bs ⊢
      ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsTo hdrPtr .full (vecHdrBytes cap bufPtr bs.length) ∗ SpqrByteVecBufOwn block cap bufPtr bs := by
  unfold SpqrByteVecOwn SpqrByteVecBufOwn
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro hp
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (pure_intro_left hp)
  rw [ptsTo_vecHdrBytes]; simp only [↓reduceIte]
  by_cases hc0 : cap = 0 <;> simp only [hc0, ↓reduceIte] <;> sep_perm

theorem spqrByteVecOwn_pack (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (cap : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8))
    (hbnd : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap) (hcap : cap < 2 ^ 63)
    (hnz : bufPtr ≠ 0#64) (hbuf : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsTo hdrPtr .full (vecHdrBytes cap bufPtr bs.length) ∗ SpqrByteVecBufOwn block cap bufPtr bs) ⊢
      SpqrByteVecOwn block hdrPtr .full bs := by
  unfold SpqrByteVecOwn SpqrByteVecBufOwn
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (pure_intro_left ⟨hbnd, hle, hcap, hnz, hbuf⟩)
  rw [ptsTo_vecHdrBytes]; simp only [↓reduceIte]
  by_cases hc0 : cap = 0 <;> simp only [hc0, ↓reduceIte] <;> sep_perm

/-- Unpack `SpqrByteVecOwn` anywhere in the spatial tail beneath `ctx ∗ regsOwn rb`. -/
theorem reaches_unpack_vec_in {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (bs : List (BitVec 8)) {Pre Rest : SepProp} {post : BitVec 64 → SepProp}
    (hpre : Pre ⊢ SpqrByteVecOwn block hdrPtr .full bs ∗ Rest)
    (hk : ∀ (cap : Nat) (bufPtr : BitVec 64),
      hdrPtr.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 → bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo hdrPtr .full (vecHdrBytes cap bufPtr bs.length) ∗ SpqrByteVecBufOwn block cap bufPtr bs ∗ Rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ Pre) post := by
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hpre)) ?_
  have hpulled : (ctx ∗ regsOwn rb ∗ SpqrByteVecOwn block hdrPtr .full bs ∗ Rest) ⊢
      ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        (ctx ∗ regsOwn rb ∗ ptsTo hdrPtr .full (vecHdrBytes cap bufPtr bs.length) ∗ SpqrByteVecBufOwn block cap bufPtr bs ∗ Rest) := by
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (spqrByteVecOwn_unpack block hdrPtr bs)))) ?_
    simp only [sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
    apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr); sep_perm
  exact Reaches.mono_pre hpulled
    (Reaches.exists_left fun cap => Reaches.exists_left fun bufPtr => Reaches.pure_left fun ⟨h1, h2, h3, h4, h5⟩ => hk cap bufPtr h1 h2 h3 h4 h5)

theorem spqrByteVecBufOwn_split (block : BitVec 64 → Nat → SepProp)
    {cap : Nat} {bufPtr : BitVec 64} {bs : List (BitVec 8)} (hle : bs.length ≤ cap) :
    SpqrByteVecBufOwn block cap bufPtr bs =
      (ptsTo bufPtr .full bs ∗ if cap = 0 then emp else ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap) := by
  unfold SpqrByteVecBufOwn
  by_cases hc0 : cap = 0
  · subst hc0; have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hnil; simp [ptsTo_nil]
  · simp [hc0]

theorem spqrByteVecBufOwn_dealloc_bupd (block : BitVec 64 → Nat → SepProp)
    {cap : Nat} {bufPtr : BitVec 64} {bs : List (BitVec 8)}
    (hcap_nz : cap ≠ 0) (hle : bs.length ≤ cap) (hbuf : bufPtr.toNat + cap ≤ 2 ^ 64) :
    SpqrByteVecBufOwn block cap bufPtr bs ⊢ |==> (ptsToUninit bufPtr cap ∗ block bufPtr cap) := by
  unfold SpqrByteVecBufOwn; simp only [hcap_nz, ↓reduceIte]
  let rem := ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
  have hb := Entails.trans (sepConj_mono_left rem (ptsTo_uninit_of_full bufPtr bs)) (bupd_frame_r _ rem)
  have hm : (ptsToUninit bufPtr bs.length ∗ rem) = (ptsToUninit bufPtr cap ∗ block bufPtr cap) := by
    dsimp only [rem]; rw [← AtomSep.sepConj_assoc, ptsToUninit_remerge_eq (outCap := cap) (by omega) rfl (by omega)]
  rw [← hm]; exact hb

/-! ## 5. Word-Extraction & Stack-Coalescing Lemmas -/

theorem readSlice_leBytes64_0 (w : BitVec 64) : word64OfBytesLE (readSlice (leBytes64 w) 0 8) 0 = w := by
  unfold readSlice; rw [List.drop_zero, List.take_of_length_le (by simp), AtomSep.word64OfBytesLE_leBytes64]

theorem word64_pair_0 (a b : BitVec 64) : word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  have hr : readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by simp [readSlice]
  rw [hr, AtomSep.word64OfBytesLE_append_leBytes64_zero]

theorem word64_pair_8 (a b : BitVec 64) : word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  have hr : readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by simp [readSlice]
  rw [hr, AtomSep.word64OfBytesLE_append_leBytes64_eight, AtomSep.word64OfBytesLE_leBytes64]

theorem readSlice_vecHdr_0 (cap : Nat) (ptr : BitVec 64) (len : Nat) :
    word64OfBytesLE (readSlice (vecHdrBytes cap ptr len) 0 8) 0 = BitVec.ofNat 64 cap := by
  unfold vecHdrBytes readSlice; simp only [List.drop_zero, List.append_assoc]
  rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp), AtomSep.word64OfBytesLE_leBytes64]

theorem readSlice_vecHdr_8 (cap : Nat) (ptr : BitVec 64) (len : Nat) :
    word64OfBytesLE (readSlice (vecHdrBytes cap ptr len) 8 8) 0 = ptr := by
  unfold vecHdrBytes readSlice; simp only [List.append_assoc]
  rw [List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp), List.nil_append,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp), AtomSep.word64OfBytesLE_leBytes64]

theorem readSlice_vecHdr_16 (cap : Nat) (ptr : BitVec 64) (len : Nat) :
    word64OfBytesLE (readSlice (vecHdrBytes cap ptr len) 16 8) 0 = BitVec.ofNat 64 len := by
  unfold vecHdrBytes readSlice
  rw [List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp), List.nil_append,
      List.take_of_length_le (by simp), AtomSep.word64OfBytesLE_leBytes64]

theorem readSlice_vecHdr_8_pair (cap : Nat) (ptr : BitVec 64) (len : Nat) :
    word64OfBytesLE (readSlice (vecHdrBytes cap ptr len) 8 16) 0 = ptr ∧
      word64OfBytesLE (readSlice (vecHdrBytes cap ptr len) 8 16) 8 = BitVec.ofNat 64 len := by
  have hr : readSlice (vecHdrBytes cap ptr len) 8 16 = leBytes64 ptr ++ leBytes64 (BitVec.ofNat 64 len) := by
    unfold vecHdrBytes readSlice; simp only [List.append_assoc]
    rw [List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp), List.nil_append, List.take_of_length_le (by simp)]
  rw [hr]; exact ⟨AtomSep.word64OfBytesLE_append_leBytes64_zero _ _, (AtomSep.word64OfBytesLE_append_leBytes64_eight ptr _).trans (AtomSep.word64OfBytesLE_leBytes64 _)⟩

theorem readSlice_auth48_0 (rCap : Nat) (rPtr : BitVec 64) (rLen : Nat) (mBs : List (BitVec 8)) :
    word64OfBytesLE (readSlice (vecHdrBytes rCap rPtr rLen ++ mBs) 0 8) 0 = BitVec.ofNat 64 rCap := by
  unfold vecHdrBytes readSlice; simp only [List.drop_zero, List.append_assoc]
  rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp), AtomSep.word64OfBytesLE_leBytes64]

theorem readSlice_auth48_8 (rCap : Nat) (rPtr : BitVec 64) (rLen : Nat) (mBs : List (BitVec 8)) :
    word64OfBytesLE (readSlice (vecHdrBytes rCap rPtr rLen ++ mBs) 8 8) 0 = rPtr := by
  unfold vecHdrBytes readSlice; simp only [List.append_assoc]
  rw [List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp), List.nil_append,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp), AtomSep.word64OfBytesLE_leBytes64]

theorem readSlice_auth48_24 (rCap : Nat) (rPtr : BitVec 64) (rLen : Nat) (mCap : Nat) (mPtr : BitVec 64) (mLen : Nat) :
    word64OfBytesLE (readSlice (vecHdrBytes rCap rPtr rLen ++ vecHdrBytes mCap mPtr mLen) 24 8) 0 = BitVec.ofNat 64 mCap := by
  unfold readSlice
  rw [List.drop_append_of_le_length (by rw [vecHdrBytes_length]), List.drop_eq_nil_of_le (by rw [vecHdrBytes_length]), List.nil_append]
  exact readSlice_vecHdr_0 mCap mPtr mLen

theorem cap_cmn_one_false {cap : Nat} (hcap : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap ≠ vecNoneNicheWord ∧ BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := by
  have hne := (cap_ne_niche_words hcap).1
  refine ⟨hne, fun h0 => hne ?_⟩; change BitVec.ofNat 64 cap = 0xffffffffffffffff#64; bv_omega

theorem auth48_copy_merge {auth48 : List (BitVec 8)} (hlen : auth48.length = 48)
    (ptr : BitVec 64) (_hbnd : ptr.toNat + 48 ≤ 2 ^ 64) :
    (ptsTo ptr .full (leBytes128 (word128OfBytesLE (readSlice auth48 0 32) 0) ++ leBytes128 (word128OfBytesLE (readSlice auth48 0 32) 16)) ∗
      ptsTo (ptr + 32#64) .full (leBytes128 (word128OfBytesLE (readSlice auth48 32 16) 0))) = ptsTo ptr .full auth48 := by
  have hr0 : (readSlice auth48 0 32).length = 32 := by unfold readSlice; simp [hlen]
  rw [leBytes128_word128OfBytesLE (by omega), leBytes128_word128OfBytesLE (by omega), leBytes128_word128_readSlice16 (by omega)]
  simp only [List.drop_zero]
  have ht0 : ((readSlice auth48 0 32).drop 16).take 16 = (readSlice auth48 0 32).drop 16 :=
    List.take_of_length_le (by rw [List.length_drop, hr0])
  rw [ht0, List.take_append_drop,
      show readSlice auth48 0 32 = auth48.take 32 by unfold readSlice; simp,
      show readSlice auth48 32 16 = auth48.drop 32 by unfold readSlice; exact List.take_of_length_le (by rw [List.length_drop, hlen])]
  have ht32 : (auth48.take 32).length = 32 := List.length_take_of_le (by omega)
  conv_rhs => rw [← List.take_append_drop 32 auth48]
  rw [ptsTo_append (by rw [ht32, List.length_drop, hlen]; omega), ht32]

theorem stack5_bupd_exit (sp0 : BitVec 64) {b8 b10 b20 b390 : List (BitVec 8)}
    (h8 : b8.length = 8) (h10 : b10.length = 8) (h20 : b20.length = 48) (h390 : b390.length = 0x50) :
    (ptsTo (sp0 + 0x8#64) .full b8 ∗ ptsTo (sp0 + 0x10#64) .full b10 ∗ ptsTo (sp0 + 0x20#64) .full b20 ∗
      ptsToUninit (sp0 + 0x58#64) 0x190 ∗ ptsToUninit (sp0 + 0x200#64) 0x190 ∗ ptsTo (sp0 + 0x390#64) .full b390) ⊢
      |==> NoHdrExitStackOwn sp0 :=
  bupd_sep (bupd_ptsTo_uninit (sp0 + 0x8#64) h8) (bupd_sep (bupd_ptsTo_uninit (sp0 + 0x10#64) h10)
    (bupd_sep (bupd_ptsTo_uninit (sp0 + 0x20#64) h20) (bupd_sep (bupd_intro _) (bupd_sep (bupd_intro _) (bupd_ptsTo_uninit (sp0 + 0x390#64) h390)))))

theorem self_56_400_bupd_uninit (selfPtr : BitVec 64) {auth48 decInitBs : List (BitVec 8)} (ep : Epoch)
    (ha : auth48.length = 48) (hd : decInitBs.length = 0x190) :
    (ptsTo selfPtr .full auth48 ∗ ptsTo (selfPtr + 0x30#64) .full (leBytes64 ep) ∗ ptsTo (selfPtr + 0x38#64) .full decInitBs) ⊢
      |==> ptsToUninit selfPtr 0x1c8 := by
  have hb := bupd_sep (bupd_ptsTo_uninit selfPtr ha) (bupd_sep (bupd_ptsTo_uninit (selfPtr + 0x30#64) (leBytes64_len ep)) (bupd_ptsTo_uninit (selfPtr + 0x38#64) hd))
  have hm : (ptsToUninit selfPtr 48 ∗ ptsToUninit (selfPtr + 0x30#64) 8 ∗ ptsToUninit (selfPtr + 0x38#64) 0x190) =
      ptsToUninit selfPtr 0x1c8 := by
    simpa only [uninitList, BitVec.add_zero] using (uninitList0_split selfPtr [48, 8, 400] 0x1c8 (by decide) rfl).symm
  rw [hm] at hb; exact hb

theorem full_frame_bupd_610 (sp0 : BitVec 64) {b0 b18 : List (BitVec 8)} (h0 : b0.length = 8) (h18 : b18.length = 8) :
    (ptsTo sp0 .full b0 ∗ NoHdrExitStackOwn sp0 ∗ ptsTo (sp0 + 0x18#64) .full b18 ∗
      ptsToUninit (sp0 + 0x50#64) 8 ∗ ptsToUninit (sp0 + 0x1e8#64) 24 ∗ ptsToUninit (sp0 + 0x3e0#64) 0x1c8 ∗
      ptsToUninit (sp0 + 0x5a8#64) 0x58 ∗ ptsToUninit (sp0 + 0x600#64) 16) ⊢
      |==> ptsToUninit sp0 0x610 := by
  unfold NoHdrExitStackOwn
  have hm : (ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 0x8#64) 8 ∗ ptsToUninit (sp0 + 0x10#64) 8 ∗
      ptsToUninit (sp0 + 0x18#64) 8 ∗ ptsToUninit (sp0 + 0x20#64) 48 ∗ ptsToUninit (sp0 + 0x50#64) 8 ∗
      ptsToUninit (sp0 + 0x58#64) 0x190 ∗ ptsToUninit (sp0 + 0x1e8#64) 24 ∗ ptsToUninit (sp0 + 0x200#64) 0x190 ∗
      ptsToUninit (sp0 + 0x390#64) 0x50 ∗ ptsToUninit (sp0 + 0x3e0#64) 0x1c8 ∗ ptsToUninit (sp0 + 0x5a8#64) 0x58 ∗
      ptsToUninit (sp0 + 0x600#64) 16) = ptsToUninit sp0 0x610 := by
    simpa only [uninitList, BitVec.add_zero] using (uninitList0_split sp0 [8, 8, 8, 8, 48, 8, 400, 24, 400, 80, 456, 88, 16] 0x610 (by decide) rfl).symm
  rw [← hm]
  refine Entails.trans (by sep_perm)
    (bupd_sep (bupd_ptsTo_uninit sp0 h0) (bupd_sep (bupd_intro _) (bupd_sep (bupd_intro _)
      (bupd_sep (bupd_ptsTo_uninit (sp0 + 0x18#64) h18) (bupd_sep (bupd_intro _) (bupd_sep (bupd_intro _)
        (bupd_sep (bupd_intro _) (bupd_sep (bupd_intro _) (bupd_sep (bupd_intro _)
          (bupd_sep (bupd_intro _) (bupd_sep (bupd_intro _) (bupd_sep (bupd_intro _) (bupd_intro _)))))))))))))

/-! ## 6. Constant-Time MAC Compare (`0x2c0..0x410`) -/

private theorem zip_take_length {α β : Type} : ∀ (xs : List α) (ys : List β), xs.zip (ys.take xs.length) = xs.zip ys
  | [], _ => rfl | _ :: _, [] => rfl | _ :: xs, _ :: ys => congrArg (_ :: ·) (zip_take_length xs ys)

private theorem byte_step_or_xor (a b : BitVec 8) (x0 : BitVec 64) :
    (((((b.zeroExtend 64 ^^^ a.zeroExtend 64).truncate 32).zeroExtend 64 |||
        (x0.truncate 32).zeroExtend 64).truncate 32).zeroExtend 64).truncate 8 = x0.truncate 8 ||| (a ^^^ b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_xor,
    hi, show i < 32 by omega, show i < 64 by omega, decide_true, Bool.true_and]
  rw [Bool.xor_comm, Bool.or_comm]

private theorem u64_lane_eor_orr (v0 : BitVec 128) (wL wR : BitVec 64) :
    ((((((wR.zeroExtend 128 ^^^ wL.zeroExtend 128).truncate 64).zeroExtend 128 |||
        v0).truncate 64).zeroExtend 128).truncate 64) = (wR ^^^ wL) ||| v0.truncate 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_xor,
    hi, show i < 128 by omega, decide_true, Bool.true_and]

private theorem reduceOr64_ubfm_eq (w : BitVec 64) :
    (((((w ||| w >>> 32 ||| (w ||| w >>> 32) >>> 16).truncate 32).zeroExtend 64 |||
        ((if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then (w ||| w >>> 32 ||| (w ||| w >>> 32) >>> 16) >>> 8
          else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then (w ||| w >>> 32 ||| (w ||| w >>> 32) >>> 16).sshiftRight 8
          else (w ||| w >>> 32 ||| (w ||| w >>> 32) >>> 16) >>> 8 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1)).truncate 32).zeroExtend 64).truncate 32).zeroExtend 64).truncate 8 =
      reduceOr64 w := by
  have hc : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  simp only [hc, ↓reduceIte]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [reduceOr64, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_ushiftRight, hi, show i < 32 by omega, show i < 64 by omega, decide_true, Bool.true_and]

private theorem neon32_final_eq {mac cmac : List (BitVec 8)} (hmac : mac.length = 32) (hcmac : cmac.length = 32) :
    let q2 := word128OfBytesLE mac 0; let q3 := word128OfBytesLE mac 16
    let q4 := word128OfBytesLE cmac 0; let q5 := word128OfBytesLE cmac 16
    let v0 := (q5 ^^^ q3) ||| (q4 ^^^ q2)
    let ext1 := ((v0 ++ v0 : BitVec 256) >>> 64).truncate 128
    reduceOr64 ((v0 ||| ext1).truncate 64) = xorOrBytes mac cmac 0#8 := by
  intro q2 q3 q4 q5 v0 ext1
  have hd0 : (v0 ||| ext1).truncate 64 = v0.truncate 64 ||| v0.extractLsb' 64 64 := by
    have ht : (v0 ||| ext1).truncate 64 = v0.truncate 64 ||| ext1.truncate 64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate_eq_setWidth, hi]
    dsimp only [ext1]; rw [ht, ext16b_eight_lo64]
  have htr : v0.truncate 64 = (q5 ^^^ q3).truncate 64 ||| (q4 ^^^ q2).truncate 64 := by
    dsimp only [v0]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate_eq_setWidth, hi]
  have hex : v0.extractLsb' 64 64 = (q5 ^^^ q3).extractLsb' 64 64 ||| (q4 ^^^ q2).extractLsb' 64 64 := by
    dsimp only [v0]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have h128_0 : ∀ {bs : List (BitVec 8)}, bs.length = 32 → word128OfBytesLE bs 0 = word128OfBytesLE (bs.take 16) 0 := fun h => by
    rw [← AtomSep.word128OfBytesLE_leBytes128 (word128OfBytesLE _ 0), AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]
  have h128_16 : ∀ {bs : List (BitVec 8)}, bs.length = 32 → word128OfBytesLE bs 16 = word128OfBytesLE (bs.drop 16) 0 := fun h => by
    rw [← AtomSep.word128OfBytesLE_leBytes128 (word128OfBytesLE _ 16), AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.take_of_length_le (by simp [h])]
  have hor : ((q5 ^^^ q3).truncate 64 ||| (q4 ^^^ q2).truncate 64) ||| ((q5 ^^^ q3).extractLsb' 64 64 ||| (q4 ^^^ q2).extractLsb' 64 64) =
      ((q4 ^^^ q2).truncate 64 ||| (q4 ^^^ q2).extractLsb' 64 64) ||| ((q5 ^^^ q3).truncate 64 ||| (q5 ^^^ q3).extractLsb' 64 64) := by
    rw [BitVec.or_comm ((q5 ^^^ q3).truncate 64), BitVec.or_comm ((q5 ^^^ q3).extractLsb' 64 64), bitvec_or4_swap]
  rw [hd0, htr, hex, hor, reduceOr64_or]
  dsimp only [q2, q3, q4, q5]
  rw [h128_0 hmac, h128_16 hmac, h128_0 hcmac, h128_16 hcmac,
      word128_xor_lo_hi (by simp [hmac]) (by simp [hcmac]), word128_xor_lo_hi (by simp [hmac]) (by simp [hcmac])]
  conv_rhs => rw [← List.take_append_drop 16 mac, ← List.take_append_drop 16 cmac]
  rw [xorOrBytes_append 0#8 (by simp [hmac, hcmac]), ← xorOrBytes_acc_or, BitVec.or_zero]

private theorem compare_byte_loop_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded noHdrRecvHdrChunkAtom pl)
    (lhs rhs : List (BitVec 8)) (hlhs_ne : lhs ≠ []) (hlhs_lt : lhs.length < 2 ^ 63) (hlen_eq : lhs.length = rhs.length)
    (pL pR : BitVec 64) (hbL : pL.toNat + lhs.length ≤ 2 ^ 64) (hbR : pR.toNat + rhs.length ≤ 2 ^ 64) (R : SepProp)
    (hx8 : rb.x8 = pL) (hx9 : rb.x9 = pR) (hx10 : rb.x10 = BitVec.ofNat 64 lhs.length)
    (hcont : ∀ rb' : MachineRegs, CalleeSavedPreserved rb rb' → rb'.x0.truncate 8 = xorOrBytes lhs rhs (rb.x0.truncate 8) →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x410#64) (ctx ∗ regsOwn rb' ∗ ptsTo pL .full lhs ∗ ptsTo pR .full rhs ∗ R) post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x3f8#64) (ctx ∗ regsOwn rb ∗ ptsTo pL .full lhs ∗ ptsTo pR .full rhs ∗ R) post := by
  induction lhs generalizing rhs pL pR rb R with
  | nil => exact absurd rfl hlhs_ne
  | cons a xs ih =>
    rcases rhs with _ | ⟨b, ys⟩; · simp at hlen_eq
    have hxy : xs.length = ys.length := by simp at hlen_eq; omega
    cases xs with
    | nil =>
      rcases ys with _ | ⟨_, _⟩
      · have hx10_1 : rb.x10 = 1#64 := by simpa using hx10
        subst hx8 hx9; sym_steps; sym_branch hbr
        · exfalso; rw [hx10_1] at hbr; simp at hbr
        · exact reaches_perm_tail (hcont _ {} (by dsimp only; rw [xorOrBytes_cons, xorOrBytes_nil_left]; exact byte_step_or_xor a b rb.x0)) (by sep_perm)
      · simp at hxy
    | cons a2 xs2 =>
      have hspL : ptsTo pL .full (a :: a2 :: xs2) = (ptsTo pL .full [a] ∗ ptsTo (pL + 1#64) .full (a2 :: xs2)) := by
        change ptsTo pL .full ([a] ++ (a2 :: xs2)) = _; rw [ptsTo_append (by simp at hbL ⊢; omega)]; rfl
      have hspR : ptsTo pR .full (b :: ys) = (ptsTo pR .full [b] ∗ ptsTo (pR + 1#64) .full ys) := by
        change ptsTo pR .full ([b] ++ ys) = _; rw [ptsTo_append (by simp at hbR ⊢; omega)]; rfl
      have hsub : BitVec.ofNat 64 ((a2 :: xs2).length + 1) - 1#64 = BitVec.ofNat 64 (a2 :: xs2).length := by
        apply BitVec.eq_of_toNat_eq
        have hm1 := toNat_ofNat_lt (n := (a2 :: xs2).length + 1) (by simp at hlhs_lt ⊢; omega)
        have hm0 := toNat_ofNat_lt (n := (a2 :: xs2).length) (by simp at hlhs_lt ⊢; omega)
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hm1]; change 1 ≤ _; omega), hm1, hm0]; change _ - 1 = _; omega
      rw [hspL, hspR]; subst hx8 hx9; sym_steps; sym_branch hbr
      · refine reaches_perm_tail
          (ih ys (List.cons_ne_nil _ _) (by simp at hlhs_lt ⊢; omega) hxy (rb.x8 + 1#64) (rb.x9 + 1#64)
            (add_ofNat_bound (n1 := 1) (n2 := (a2 :: xs2).length) (by simpa [Nat.add_comm] using hbL))
            (add_ofNat_bound (n1 := 1) (n2 := ys.length) (by simpa [Nat.add_comm] using hbR))
            (ptsTo rb.x8 .full [a] ∗ ptsTo rb.x9 .full [b] ∗ R) rfl rfl (by dsimp only; rw [hx10]; exact hsub)
            fun rb' hcs hacc => reaches_perm_tail
              (hcont rb' (CalleeSavedPreserved.trans {} hcs) (by rw [hacc]; dsimp only; rw [byte_step_or_xor, xorOrBytes_cons]))
              (by rw [hspL, hspR]; sep_perm)) (by sep_perm)
      · exfalso
        have hne1 : rb.x10 ≠ 1#64 := fun heq => by
          rw [hx10] at heq; have hto := congrArg BitVec.toNat heq
          rw [toNat_ofNat_lt (by simp at hlhs_lt ⊢; omega)] at hto; change (a :: a2 :: xs2).length = 1 at hto; simp at hto
        exact hne1 (bne_eq_false_iff_eq.mp hbr)

private theorem compare_u64_loop_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded noHdrRecvHdrChunkAtom pl)
    (k : Nat) (hk : 1 ≤ k) (hk_lt : 8 * k < 2 ^ 63)
    (lhs8 rhs8 : List (BitVec 8)) (hlhs : lhs8.length = 8 * k) (hrhs : rhs8.length = 8 * k)
    (pL pR : BitVec 64) (hbL : pL.toNat + 8 * k ≤ 2 ^ 64) (hbR : pR.toNat + 8 * k ≤ 2 ^ 64)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx11 : rb.x11 = pL) (hx10 : rb.x10 = pR) (hx9 : rb.x9 = 0#64 - BitVec.ofNat 64 (8 * k))
    (hcont : ∀ rb' : MachineRegs, CalleeSavedPreserved rb rb' → rb'.x8 = rb.x8 →
      reduceOr64 (rb'.simd.v0.truncate 64) = xorOrBytes lhs8 rhs8 (reduceOr64 (rb.simd.v0.truncate 64)) →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x3cc#64) (ctx ∗ regsOwn rb' ∗ ptsTo pL .full lhs8 ∗ ptsTo pR .full rhs8 ∗ R) post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x3b4#64) (ctx ∗ regsOwn rb ∗ ptsTo pL .full lhs8 ∗ ptsTo pR .full rhs8 ∗ R) post := by
  induction k generalizing lhs8 rhs8 pL pR rb R with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero =>
      have hx9_8 : rb.x9 + 8#64 = 0#64 := by rw [hx9]; bv_omega
      subst hx11 hx10; sym_steps; sym_branch hbr
      · exfalso; rw [hx9_8] at hbr; simp at hbr
      · exact reaches_perm_tail (hcont _ {} rfl (by dsimp only; rw [u64_lane_eor_orr, reduceOr64_or, reduceOr64_xor_word64 (by omega) (by omega), BitVec.or_comm, ← xorOrBytes_acc_or, BitVec.or_zero])) (by sep_perm)
    | succ k2 =>
      have hLt : (lhs8.take 8).length = 8 := List.length_take_of_le (by omega)
      have hRt : (rhs8.take 8).length = 8 := List.length_take_of_le (by omega)
      have hLd : (lhs8.drop 8).length = 8 * (k2 + 1) := by rw [List.length_drop, hlhs]; omega
      have hRd : (rhs8.drop 8).length = 8 * (k2 + 1) := by rw [List.length_drop, hrhs]; omega
      have hspL : ptsTo pL .full lhs8 = (ptsTo pL .full (lhs8.take 8) ∗ ptsTo (pL + 8#64) .full (lhs8.drop 8)) := by
        conv_lhs => rw [← List.take_append_drop 8 lhs8]
        rw [ptsTo_append (by rw [hLt, hLd]; omega), hLt]
      have hspR : ptsTo pR .full rhs8 = (ptsTo pR .full (rhs8.take 8) ∗ ptsTo (pR + 8#64) .full (rhs8.drop 8)) := by
        conv_lhs => rw [← List.take_append_drop 8 rhs8]
        rw [ptsTo_append (by rw [hRt, hRd]; omega), hRt]
      have hx9_step : rb.x9 + 8#64 = 0#64 - BitVec.ofNat 64 (8 * (k2 + 1)) := by
        rw [hx9]
        have hmul : BitVec.ofNat 64 (8 * (k2 + 1 + 1)) = BitVec.ofNat 64 (8 * (k2 + 1)) + 8#64 := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
          change 8 * (k2 + 1 + 1) = (8 * (k2 + 1) + 8) % 2 ^ 64; rw [Nat.mod_eq_of_lt (by omega)]; omega
        change 0#64 - BitVec.ofNat 64 (8 * (k2 + 1 + 1)) + 8#64 = _; rw [hmul]; bv_omega
      have hx9_nz : rb.x9 + 8#64 ≠ 0#64 := fun hz => by
        rw [hx9_step] at hz; exact bv64_ofNat_ne_zero (n := 8 * (k2 + 1)) (by omega) (by omega) (by bv_omega)
      rw [hspL, hspR]; subst hx11 hx10; sym_steps; sym_branch hbr
      · refine reaches_perm_tail
          (ih (by omega) (by omega) (lhs8.drop 8) (rhs8.drop 8) hLd hRd (rb.x11 + 8#64) (rb.x10 + 8#64)
            (add_ofNat_bound (n1 := 8) (n2 := 8 * (k2 + 1)) (by omega)) (add_ofNat_bound (n1 := 8) (n2 := 8 * (k2 + 1)) (by omega))
            _ (ptsTo rb.x11 .full (lhs8.take 8) ∗ ptsTo rb.x10 .full (rhs8.take 8) ∗ R) rfl rfl hx9_step
            fun rb' hcs hx8_eq hacc => reaches_perm_tail
              (hcont rb' (CalleeSavedPreserved.trans {} hcs) hx8_eq (by
                rw [hacc]; dsimp only
                rw [u64_lane_eor_orr, reduceOr64_or, reduceOr64_xor_word64 hLt hRt, BitVec.or_comm, ← xorOrBytes_acc_or (lhs8.take 8), BitVec.or_zero]
                conv_rhs => rw [← List.take_append_drop 8 lhs8, ← List.take_append_drop 8 rhs8]
                rw [xorOrBytes_append _ (by omega)]))
              (by rw [hspL, hspR]; sep_perm)) (by sep_perm)
      · exfalso; exact hx9_nz (bne_eq_false_iff_eq.mp hbr)

private theorem reaches_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : ∀ r' : MachineRegs, r' = r → Reaches onExit pc (ctx ∗ regsOwn r' ∗ P) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ P) post :=
  hk r rfl

theorem no_hdr_compare_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded noHdrRecvHdrChunkAtom pl)
    (mac cmac : List (BitVec 8)) (hmac_le : mac.length ≤ 32) (hcmac_len : cmac.length = 32)
    (macPtr cmacPtr : BitVec 64)
    (hmac_bnd : mac.length = 0 ∨ macPtr.toNat + mac.length ≤ 2 ^ 64) (hcmac_bnd : cmacPtr.toNat + 32 ≤ 2 ^ 64)
    (rb : MachineRegs) (hx22 : rb.x22 = BitVec.ofNat 64 mac.length) (hx26 : rb.x26 = BitVec.ofNat 64 (mac.length + 64))
    (hx23 : rb.x23 = macPtr) (hx28 : rb.x28 = cmacPtr) (R : SepProp) (post : BitVec 64 → SepProp)
    (hcont : ∀ rb' : MachineRegs, CalleeSavedPreserved rb rb' → rb'.x0.truncate 8 = xorOrBytes mac cmac 0#8 →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x410#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo (rb.x29 - 0x38#64) .full (leBytes64 32#64) ∗
          (if mac.length = 0 then emp else ptsTo macPtr .full mac) ∗ ptsTo cmacPtr .full cmac ∗ R) post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x2c0#64)
      (ctx ∗ regsOwn rb ∗ ptsTo (rb.x29 - 0x38#64) .full (leBytes64 32#64) ∗
        (if mac.length = 0 then emp else ptsTo macPtr .full mac) ∗ ptsTo cmacPtr .full cmac ∗ R) post := by
  by_cases hm0 : mac.length = 0
  · have hnil : mac = [] := List.eq_nil_of_length_eq_zero hm0
    have hx22_0 : rb.x22 = 0#64 := by simp [hx22, hm0]
    sym_branch hbr
    · sym_steps; exact hcont _ {} (by simp [hnil])
    · exfalso; rw [hx22_0] at hbr; simp at hbr
  · have hm_pos : 1 ≤ mac.length := by omega
    have hm_bnd : macPtr.toNat + mac.length ≤ 2 ^ 64 := hmac_bnd.resolve_left hm0
    simp only [hm0, ↓reduceIte] at hcont ⊢
    have hx22_nz : rb.x22 ≠ 0#64 := by rw [hx22]; exact bv64_ofNat_ne_zero (by omega) (by omega)
    have hx22_nat : rb.x22.toNat = mac.length := by rw [hx22, toNat_ofNat_lt (by omega)]
    have hbounds_sub : (rb.x26 - 0x41#64).toNat = mac.length - 1 := by
      rw [hx26]; have hm1 := toNat_ofNat_lt (n := mac.length + 64) (by omega)
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hm1]; change 65 ≤ _; omega), hm1]; change _ - 65 = _; omega
    sym_branch hbr_cbz
    · exfalso; exact hx22_nz (beq_iff_eq.mp hbr_cbz)
    · sym_steps; sym_branch hbr_ls
      · exfalso; have hle := of_decide_eq_true hbr_ls; rw [BitVec.le_def, hbounds_sub] at hle; change 32 ≤ _ at hle; omega
      · sym_steps
        by_cases hm8 : mac.length < 8
        · sym_branch hbr_hs8
          · exfalso; have hge := of_decide_eq_true hbr_hs8; rw [BitVec.le_def, hx22_nat] at hge; change 8 ≤ _ at hge; omega
          · have hrem_eq : rb.x26 - 0x40#64 = BitVec.ofNat 64 mac.length := by
              rw [hx26]; apply BitVec.eq_of_toNat_eq
              have hm1 := toNat_ofNat_lt (n := mac.length + 64) (by omega)
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hm1]; change 64 ≤ _; omega), hm1, toNat_ofNat_lt (n := mac.length) (by omega)]
              change mac.length + 64 - 64 = mac.length; omega
            have hcm_sp : ptsTo cmacPtr .full cmac = (ptsTo cmacPtr .full (cmac.take mac.length) ∗ ptsTo (cmacPtr + BitVec.ofNat 64 mac.length) .full (cmac.drop mac.length)) := by
              conv_lhs => rw [← List.take_append_drop mac.length cmac]
              have ht : (cmac.take mac.length).length = mac.length := List.length_take_of_le (by omega)
              rw [ptsTo_append (by rw [ht, List.length_drop, hcmac_len]; omega), ht]
            sym_steps 7; rw [hcm_sp]
            refine reaches_perm_tail
              (compare_byte_loop_reaches hcode mac (cmac.take mac.length) (List.ne_nil_of_length_pos hm_pos) (by omega)
                (by rw [List.length_take_of_le (by omega)]) macPtr cmacPtr hm_bnd (by rw [List.length_take_of_le (by omega)]; omega)
                (ptsTo (rb.x29 - 0x38#64) .full (leBytes64 32#64) ∗ ptsTo (cmacPtr + BitVec.ofNat 64 mac.length) .full (cmac.drop mac.length) ∗ R)
                hx23 hx28 hrem_eq fun rb1 hcs1 hacc =>
                reaches_perm_tail (hcont rb1 (CalleeSavedPreserved.trans {} hcs1) (by rw [hacc]; dsimp only [xorOrBytes]; rw [zip_take_length]; rfl)) (by rw [hcm_sp]; sep_perm)) (by sep_perm)
        · sym_branch hbr_hs8
          · sym_steps
            by_cases hm32 : mac.length < 32
            · sym_branch hbr_hs32
              · exfalso; have hge := of_decide_eq_true hbr_hs32; rw [BitVec.le_def, hx22_nat] at hge; change 32 ≤ _ at hge; omega
              · sym_steps 3
                let k := mac.length / 8
                have hmask8 : rb.x22 &&& 0x7ffffffffffffff8#64 = BitVec.ofNat 64 (8 * k) := by
                  rw [hx22]; apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_and, toNat_ofNat_lt (n := mac.length) (by omega), toNat_ofNat_lt (n := 8 * k) (by omega)]
                  change mac.length &&& (2 ^ 63 - 8) = 8 * (mac.length / 8)
                  rcases (by omega : mac.length = 8 ∨ mac.length = 9 ∨ mac.length = 10 ∨ mac.length = 11 ∨ mac.length = 12 ∨ mac.length = 13 ∨ mac.length = 14 ∨ mac.length = 15 ∨
                    mac.length = 16 ∨ mac.length = 17 ∨ mac.length = 18 ∨ mac.length = 19 ∨ mac.length = 20 ∨ mac.length = 21 ∨ mac.length = 22 ∨ mac.length = 23 ∨
                    mac.length = 24 ∨ mac.length = 25 ∨ mac.length = 26 ∨ mac.length = 27 ∨ mac.length = 28 ∨ mac.length = 29 ∨ mac.length = 30 ∨ mac.length = 31) with
                    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]
                have hmac_sp : ptsTo macPtr .full mac = (ptsTo macPtr .full (mac.take (8 * k)) ∗ ptsTo (macPtr + BitVec.ofNat 64 (8 * k)) .full (mac.drop (8 * k))) := by
                  conv_lhs => rw [← List.take_append_drop (8 * k) mac]
                  have ht : (mac.take (8 * k)).length = 8 * k := List.length_take_of_le (by omega)
                  rw [ptsTo_append (by rw [ht, List.length_drop]; omega), ht]
                have hcm_sp8 : ptsTo cmacPtr .full cmac = (ptsTo cmacPtr .full (cmac.take (8 * k)) ∗ ptsTo (cmacPtr + BitVec.ofNat 64 (8 * k)) .full (cmac.drop (8 * k))) := by
                  conv_lhs => rw [← List.take_append_drop (8 * k) cmac]
                  have ht : (cmac.take (8 * k)).length = 8 * k := List.length_take_of_le (by omega)
                  rw [ptsTo_append (by rw [ht, List.length_drop, hcmac_len]; omega), ht]
                sym_steps to 0x3b4; rw [hmac_sp, hcm_sp8]
                apply reaches_bind_regs; intro rb_m hrb_m
                have hcs_m : CalleeSavedPreserved rb rb_m := by rw [hrb_m]; exact {}
                apply reaches_perm_tail
                · apply compare_u64_loop_reaches hcode k (by omega) (by omega) (mac.take (8 * k)) (cmac.take (8 * k))
                    (List.length_take_of_le (by omega)) (List.length_take_of_le (by omega)) macPtr cmacPtr (by omega) (by omega) rb_m
                    (ptsTo (macPtr + BitVec.ofNat 64 (8 * k)) .full (mac.drop (8 * k)) ∗ ptsTo (cmacPtr + BitVec.ofNat 64 (8 * k)) .full (cmac.drop (8 * k)) ∗
                      ptsTo (rb.x29 - 0x38#64) .full (leBytes64 32#64) ∗ R) post
                  · rw [hrb_m]; dsimp only; rw [hx23]
                  · rw [hrb_m]; dsimp only; rw [hx28]
                  · rw [hrb_m]; dsimp only; rw [hmask8]
                  · intro rb1 hcs1 hx8_1 hacc8
                    have hcs1_0 : CalleeSavedPreserved rb rb1 := CalleeSavedPreserved.trans hcs_m hcs1
                    have hx8_val : rb1.x8 = BitVec.ofNat 64 (8 * k) := hx8_1.trans (by rw [hrb_m]; exact hmask8)
                    have hacc8' : reduceOr64 (rb1.simd.v0.truncate 64) = xorOrBytes (mac.take (8 * k)) (cmac.take (8 * k)) 0#8 := by
                      rw [hrb_m] at hacc8; simpa using hacc8
                    sym_steps
                    by_cases hmod0 : mac.length = 8 * k
                    · have heq8 : rb1.x22 = rb1.x8 := by rw [hcs1_0.x22_eq, hx22, hx8_val, hmod0]
                      sym_branch hbr_eq8
                      · exact reaches_perm_tail (hcont _ (CalleeSavedPreserved.trans hcs1_0 {})
                          (by dsimp only; rw [reduceOr64_ubfm_eq, hacc8', List.take_of_length_le (by omega), ← hmod0]; unfold xorOrBytes; rw [zip_take_length]))
                          (by rw [hmac_sp, hcm_sp8]; sep_perm)
                      · exfalso; rw [heq8] at hbr_eq8; simp at hbr_eq8
                    · have hne8 : rb1.x22 ≠ rb1.x8 := fun he => by
                        rw [hcs1_0.x22_eq, hx22, hx8_val] at he; have hto := congrArg BitVec.toNat he
                        rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)] at hto; exact hmod0 hto
                      sym_branch hbr_eq8
                      · exfalso; exact hne8 (beq_iff_eq.mp hbr_eq8)
                      · let rem := mac.length - 8 * k
                        have hrem_bv : rb1.x26 - rb1.x8 - 0x40#64 = BitVec.ofNat 64 rem := by
                          rw [hcs1_0.x26_eq, hx26, hx8_val]; apply BitVec.eq_of_toNat_eq
                          have hm1 := toNat_ofNat_lt (n := mac.length + 64) (by omega); have hm2 := toNat_ofNat_lt (n := 8 * k) (by omega)
                          have hs1 : (BitVec.ofNat 64 (mac.length + 64) - BitVec.ofNat 64 (8 * k)).toNat = mac.length + 64 - 8 * k := by
                            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hm1, hm2]; omega), hm1, hm2]
                          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hs1]; change 64 ≤ _; omega), hs1, toNat_ofNat_lt (n := rem) (by omega)]
                          change _ - 64 = rem; omega
                        have hcm_rem : ptsTo (cmacPtr + BitVec.ofNat 64 (8 * k)) .full (cmac.drop (8 * k)) =
                            (ptsTo (cmacPtr + BitVec.ofNat 64 (8 * k)) .full ((cmac.drop (8 * k)).take rem) ∗
                              ptsTo ((cmacPtr + BitVec.ofNat 64 (8 * k)) + BitVec.ofNat 64 rem) .full ((cmac.drop (8 * k)).drop rem)) := by
                          conv_lhs => rw [← List.take_append_drop rem (cmac.drop (8 * k))]
                          have ht : ((cmac.drop (8 * k)).take rem).length = rem := List.length_take_of_le (by rw [List.length_drop, hcmac_len]; omega)
                          rw [ptsTo_append (by rw [ht, List.length_drop, List.length_drop, hcmac_len]; omega), ht]
                        sym_steps to 0x3f8; rw [hcm_rem]
                        apply reaches_perm_tail
                        · apply compare_byte_loop_reaches hcode (mac.drop (8 * k)) ((cmac.drop (8 * k)).take rem)
                            (List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)) (by rw [List.length_drop]; omega)
                            (by rw [List.length_drop, List.length_take_of_le (by rw [List.length_drop, hcmac_len]; omega)])
                            (macPtr + BitVec.ofNat 64 (8 * k)) (cmacPtr + BitVec.ofNat 64 (8 * k))
                            (add_ofNat_bound (n1 := 8 * k) (n2 := (mac.drop (8 * k)).length) (by rw [List.length_drop]; omega))
                            (add_ofNat_bound (n1 := 8 * k) (n2 := ((cmac.drop (8 * k)).take rem).length) (by rw [List.length_take_of_le (by rw [List.length_drop, hcmac_len]; omega)]; omega))
                            (ptsTo macPtr .full (mac.take (8 * k)) ∗ ptsTo cmacPtr .full (cmac.take (8 * k)) ∗
                              ptsTo ((cmacPtr + BitVec.ofNat 64 (8 * k)) + BitVec.ofNat 64 rem) .full ((cmac.drop (8 * k)).drop rem) ∗
                              ptsTo (rb.x29 - 0x38#64) .full (leBytes64 32#64) ∗ R)
                            (by dsimp only; rw [hcs1_0.x23_eq, hx23, hx8_val]) (by dsimp only; rw [hcs1_0.x28_eq, hx28, hx8_val])
                            (by dsimp only; rw [List.length_drop]; exact hrem_bv)
                          intro rb2 hcs2 hacc_rem
                          exact reaches_perm_tail
                            (hcont rb2 (CalleeSavedPreserved.trans hcs1_0 (CalleeSavedPreserved.trans {} hcs2)) (by
                              rw [hacc_rem]; dsimp only; rw [reduceOr64_ubfm_eq, hacc8']
                              conv_rhs => rw [← List.take_append_drop (8 * k) mac, ← List.take_append_drop (8 * k) cmac]
                              rw [xorOrBytes_append 0#8 (by rw [List.length_take_of_le (by omega), List.length_take_of_le (by omega)])]
                              rw [show rem = (mac.drop (8 * k)).length by rw [List.length_drop]]; unfold xorOrBytes; rw [zip_take_length]))
                            (by rw [hmac_sp, hcm_sp8, hcm_rem]; sep_perm)
                        · sep_perm
                · sep_perm
            · have hmac32 : mac.length = 32 := by omega
              have hx22_32 : rb.x22 = 32#64 := by simp [hx22, hmac32]
              sym_branch hbr_hs32
              · subst hx23 hx28; sym_steps; sym_branch hbr_l32
                · exfalso; rw [hx22_32] at hbr_l32; simp at hbr_l32
                · sym_steps; sym_branch hbr_e32
                  · exact reaches_perm_tail (hcont _ {} (by dsimp only; rw [reduceOr64_ubfm_eq]; exact neon32_final_eq hmac32 hcmac_len)) (by sep_perm)
                  · exfalso; rw [hx22_32] at hbr_e32; simp at hbr_e32
              · exfalso; rw [hx22_32] at hbr_hs32; simp at hbr_hs32
          · exfalso; exact (of_decide_eq_false hbr_hs8) (by rw [BitVec.le_def, hx22_nat]; change 8 ≤ _; omega)

/-! ## 7. Shared Cleanup `0x4c0..0x4dc`, `0x4b0..0x4dc`, & `0x4ac..0x4dc` -/

private theorem polyDecoder_tail_bupd_uninit (ptr : BitVec 64) (ptsNeeded : Nat) (isComp : Bool)
    {pad7 : List (BitVec 8)} (hp7 : pad7.length = 7) :
    (ptsToUninit ptr 0x180 ∗ ptsToU64 (ptr + 0x180#64) .full (BitVec.ofNat 64 ptsNeeded) ∗
      ptsToU8 (ptr + 0x188#64) .full (if isComp then 1#8 else 0#8) ∗ ptsTo (ptr + 0x189#64) .full pad7) ⊢
      |==> ptsToUninit ptr 0x190 := by
  unfold ptsToU64 ptsToU8
  let b16 := leBytes64 (BitVec.ofNat 64 ptsNeeded) ++ ([if isComp then 1#8 else 0#8] ++ pad7)
  have hb16 : b16.length = 16 := by dsimp only [b16]; simp [hp7]
  have hm16 : (ptsTo (ptr + 0x180#64) .full (leBytes64 (BitVec.ofNat 64 ptsNeeded)) ∗
      ptsTo (ptr + 0x188#64) .full [if isComp then 1#8 else 0#8] ∗ ptsTo (ptr + 0x189#64) .full pad7) =
      ptsTo (ptr + 0x180#64) .full b16 := by
    dsimp only [b16]; rw [ptsTo_append (by simp [hp7]), ptsTo_append (by simp [hp7])]
    change _ = (ptsTo (ptr + 0x180#64) .full _ ∗ (ptsTo ((ptr + 0x180#64) + 8#64) .full _ ∗ ptsTo (((ptr + 0x180#64) + 8#64) + 1#64) .full _))
    simp only [BitVec.add_assoc]; rfl
  rw [hm16]
  have hb := Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full (ptr + 0x180#64) b16)) (bupd_frame_l (ptsToUninit ptr 0x180) _)
  rw [hb16, ptsToUninit_remerge_eq (outCap := 0x190) (by decide) rfl (by decide)] at hb; exact hb

private theorem polyDecoderOwn_unpack_for_drop (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dec : PolyDecoder) :
    PolyDecoderOwn block ptr .full dec ⊢
      ∃ₛ pad7 : List (BitVec 8), ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ dec.pts.length = 16 ∧ pad7.length = 7⌝ ∗
        SortedSetSliceOwn block ptr .full dec.pts ∗ ptsToU64 (ptr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
        ptsToU8 (ptr + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8) ∗ ptsTo (ptr + 0x189#64) .full pad7 := by
  unfold PolyDecoderOwn; apply sepExists_elim; intro pad7; apply pure_sepConj_elim_left; rintro ⟨h1, h2, _, h3⟩
  refine Entails.trans ?_ (sepExists_intro _ pad7); exact pure_intro_left ⟨h1, h2, h3⟩

section NoHdrCleanup
variable {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (hpl : SpqrRecvPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded noHdrRecvHdrChunkAtom pl)
  (deps : SpqrRecvDeps F K onExit pl ctx m)
  (sp0 : BitVec 64) (hdrFullPtr : BitVec 64) (hdrFullCap : Nat) (hdrFull : List (BitVec 8))
  (dec' : PolyDecoder) (pa sa stackCap : Nat)
include hpl hcode

theorem no_hdr_cleanup_4c0_reaches
    (hsp_al : sp0.toNat % 16 = 0) (hdec_bnd : (sp0 + 0x58#64).toNat + 0x190 ≤ 2 ^ 64)
    (hhdr_le : hdrFull.length ≤ hdrFullCap) (hhdr_cap : hdrFullCap < 2 ^ 63)
    (hhdr_nz : hdrFullPtr ≠ 0#64) (hhdr_bnd : hdrFullPtr.toNat + hdrFullCap ≤ 2 ^ 64)
    (hsn_dealloc : deps.deallocSN ≤ stackCap) (hsn_drop : deps.dropSortedSet16SN ≤ stackCap)
    {rb : MachineRegs} {post : BitVec 64 → SepProp} (R : SepProp)
    (hsp : rb.sp = sp0) (hx20 : rb.x20 = BitVec.ofNat 64 hdrFullCap) (hx21 : rb.x21 = hdrFullPtr)
    (hcont : ∀ (rb' : MachineRegs) (pa' : Nat), rb'.sp = sp0 → SimdEq rb rb' → pa ≤ pa' →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4dc#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow sp0 stackCap ∗ ptsToUninit (sp0 + 0x58#64) 0x190 ∗ m.Heap pa' sa ∗ R) post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4c0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 stackCap ∗ SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull ∗
        PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗ m.Heap pa sa ∗ R) post := by
  have _hv4d0 := hpl.ven_no_hdr 0x4d0 (by decide)
  have _hv4d8 := hpl.ven_no_hdr 0x4d8 (by decide)
  have hat4d4 : ∀ rb1 : MachineRegs, rb1.sp = sp0 → SimdEq rb rb1 →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4d4#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow sp0 stackCap ∗ PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗ m.Heap pa sa ∗ R) post := by
    intro rb1 hsp1 hsimd1
    have hrb1 : rb1 = { rb1 with sp := sp0 } := by cases rb1; dsimp only at hsp1; subst hsp1; rfl
    rw [hrb1]
    have hunp : (ctx ∗ regsOwn { rb1 with sp := sp0 } ∗ StackBelow sp0 stackCap ∗
          PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗ m.Heap pa sa ∗ R) ⊢
        ∃ₛ pad7 : List (BitVec 8),
          ⌜(sp0 + 0x58#64).toNat + 0x190 ≤ 2 ^ 64 ∧ dec'.pts.length = 16 ∧ pad7.length = 7⌝ ∗
          (ctx ∗ regsOwn { rb1 with sp := sp0 } ∗ StackBelow sp0 stackCap ∗
            SortedSetSliceOwn m.Block (sp0 + 0x58#64) .full dec'.pts ∗
            ptsToU64 ((sp0 + 0x58#64) + 0x180#64) .full (BitVec.ofNat 64 dec'.ptsNeeded) ∗
            ptsToU8 ((sp0 + 0x58#64) + 0x188#64) .full (if dec'.isComplete then 1#8 else 0#8) ∗
            ptsTo ((sp0 + 0x58#64) + 0x189#64) .full pad7 ∗ m.Heap pa sa ∗ R) := by
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (polyDecoderOwn_unpack_for_drop m.Block (sp0 + 0x58#64) dec'))))) ?_
      simp only [sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
      apply sepExists_elim; intro pad7; refine Entails.trans ?_ (sepExists_intro _ pad7); sep_perm
    refine Reaches.mono_pre hunp (Reaches.exists_left fun pad7 => Reaches.pure_left fun ⟨_, hpts16, hpad7⟩ => ?_)
    sym_steps
    have hpure_drop : sp0 + 0x58#64 = sp0 + 0x58#64 ∧ (sp0 + 0x58#64).toNat + 0x180 ≤ 2 ^ 64 := ⟨rfl, by omega⟩
    sym_call (deps.drop_sorted_set16_ok (sp0 + 0x58#64) dec'.pts pa sa hpts16)
    have hc_drop := hcs
    refine reaches_unpack_call_exists fun pa' hpa' => ?_
    refine reaches_bupd_in (polyDecoder_tail_bupd_uninit (sp0 + 0x58#64) dec'.ptsNeeded dec'.isComplete hpad7) (by sep_cancel; exact Entails.rfl) ?_
    exact reaches_perm_tail (hcont _ pa' rfl (hsimd1.step_cs hc_drop).trans_rfl hpa') (by sep_perm)
  by_cases hc0 : hdrFullCap = 0
  · subst hc0; have hx20_0 : rb.x20 = 0#64 := by simpa using hx20
    sym_branch hbr
    · unfold SpqrByteVecBufOwn; simp only [↓reduceIte]
      exact reaches_perm_tail (hat4d4 _ hsp (SimdEq.refl rb).trans_rfl) (by sep_perm)
    · exfalso; rw [hx20_0] at hbr; simp at hbr
  · have hx20_nz : rb.x20 ≠ 0#64 := by rw [hx20]; exact bv64_ofNat_ne_zero (by omega) (by omega)
    sym_branch hbr
    · exfalso; exact hx20_nz (beq_iff_eq.mp hbr)
    · refine reaches_bupd_in (spqrByteVecBufOwn_dealloc_bupd m.Block hc0 hhdr_le hhdr_bnd) (by sep_cancel; exact Entails.rfl) ?_
      have hrb_sp : rb = { rb with sp := sp0 } := by cases rb; dsimp only at hsp; subst hsp; rfl
      rw [hrb_sp]; sym_steps
      have hpure_free : rb.x21 = hdrFullPtr ∧ hdrFullPtr ≠ 0#64 := ⟨hx21, hhdr_nz⟩
      sym_call (deps.dealloc_no_refund_ok hdrFullPtr hdrFullCap pa sa)
      exact reaches_perm_tail (hat4d4 _ rfl ((SimdEq.refl rb).step_cs hcs).trans_rfl) (by sep_perm)

theorem no_hdr_cleanup_4b0_reaches (macPtr : BitVec 64) (mac : List (BitVec 8))
    (hsp_al : sp0.toNat % 16 = 0) (hdec_bnd : (sp0 + 0x58#64).toNat + 0x190 ≤ 2 ^ 64)
    (hmac_nz : macPtr ≠ 0#64) (hhdr_le : hdrFull.length ≤ hdrFullCap) (hhdr_cap : hdrFullCap < 2 ^ 63)
    (hhdr_nz : hdrFullPtr ≠ 0#64) (hhdr_bnd : hdrFullPtr.toNat + hdrFullCap ≤ 2 ^ 64)
    (hsn_dealloc : deps.deallocSN ≤ stackCap) (hsn_drop : deps.dropSortedSet16SN ≤ stackCap)
    {rb : MachineRegs} {post : BitVec 64 → SepProp} (R : SepProp)
    (hsp : rb.sp = sp0) (hx23 : rb.x23 = macPtr)
    (hx20 : rb.x20 = BitVec.ofNat 64 hdrFullCap) (hx21 : rb.x21 = hdrFullPtr)
    (hcont : ∀ (rb' : MachineRegs) (pa' : Nat), rb'.sp = sp0 → SimdEq rb rb' → pa ≤ pa' →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4dc#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow sp0 stackCap ∗ ptsToUninit (sp0 + 0x58#64) 0x190 ∗ m.Heap pa' sa ∗ R) post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4b0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 stackCap ∗ ptsTo macPtr .full mac ∗ m.Block macPtr mac.length ∗
        SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull ∗ PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗
        m.Heap pa sa ∗ R) post := by
  have _hv4bc := hpl.ven_no_hdr 0x4bc (by decide)
  refine reaches_bupd_in (ptsTo_uninit_of_full macPtr mac) (by sep_cancel; exact Entails.rfl) ?_
  have hrb_sp : rb = { rb with sp := sp0 } := by cases rb; dsimp only at hsp; subst hsp; rfl
  rw [hrb_sp]; sym_steps
  have hpure_free : rb.x23 = macPtr ∧ macPtr ≠ 0#64 := ⟨hx23, hmac_nz⟩
  sym_call (deps.dealloc_no_refund_ok macPtr mac.length pa sa)
  have hc_free := hcs
  exact reaches_perm_tail
    (no_hdr_cleanup_4c0_reaches hpl hcode deps sp0 hdrFullPtr hdrFullCap hdrFull dec' pa sa stackCap
      hsp_al hdec_bnd hhdr_le hhdr_cap hhdr_nz hhdr_bnd hsn_dealloc hsn_drop R rfl hx20 hx21
      fun rb' pa' hsp' hsimd' hpa' => hcont rb' pa' hsp' (((SimdEq.refl rb).step_cs hc_free).step_simd hsimd') hpa')
    (by sep_perm)

theorem no_hdr_cleanup_4ac_reaches (macPtr : BitVec 64) (mac : List (BitVec 8))
    (hsp_al : sp0.toNat % 16 = 0) (hdec_bnd : (sp0 + 0x58#64).toNat + 0x190 ≤ 2 ^ 64)
    (hmac_le : mac.length ≤ 32) (hmac_nz : macPtr ≠ 0#64)
    (hhdr_le : hdrFull.length ≤ hdrFullCap) (hhdr_cap : hdrFullCap < 2 ^ 63)
    (hhdr_nz : hdrFullPtr ≠ 0#64) (hhdr_bnd : hdrFullPtr.toNat + hdrFullCap ≤ 2 ^ 64)
    (hsn_dealloc : deps.deallocSN ≤ stackCap) (hsn_drop : deps.dropSortedSet16SN ≤ stackCap)
    {rb : MachineRegs} {post : BitVec 64 → SepProp} (R : SepProp)
    (hsp : rb.sp = sp0) (hx22 : rb.x22 = BitVec.ofNat 64 mac.length) (hx23 : rb.x23 = macPtr)
    (hx20 : rb.x20 = BitVec.ofNat 64 hdrFullCap) (hx21 : rb.x21 = hdrFullPtr)
    (hcont : ∀ (rb' : MachineRegs) (pa' : Nat), rb'.sp = sp0 → SimdEq rb rb' → pa ≤ pa' →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4dc#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow sp0 stackCap ∗ ptsToUninit (sp0 + 0x58#64) 0x190 ∗ m.Heap pa' sa ∗ R) post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4ac#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 stackCap ∗
        (if mac.length = 0 then emp else ptsTo macPtr .full mac ∗ m.Block macPtr mac.length) ∗
        SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull ∗ PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗
        m.Heap pa sa ∗ R) post := by
  by_cases hm0 : mac.length = 0
  · have hx22_0 : rb.x22 = 0#64 := by simp [hx22, hm0]
    simp only [hm0, ↓reduceIte]; sym_branch hbr
    · exact reaches_perm_tail
        (no_hdr_cleanup_4c0_reaches hpl hcode deps sp0 hdrFullPtr hdrFullCap hdrFull dec' pa sa stackCap
          hsp_al hdec_bnd hhdr_le hhdr_cap hhdr_nz hhdr_bnd hsn_dealloc hsn_drop R hsp hx20 hx21
          fun rb' pa' hsp' hsimd' hpa' => hcont rb' pa' hsp' ((SimdEq.refl rb).step_simd hsimd') hpa') (by sep_perm)
    · exfalso; rw [hx22_0] at hbr; simp at hbr
  · have hx22_nz : rb.x22 ≠ 0#64 := by rw [hx22]; exact bv64_ofNat_ne_zero (by omega) (by omega)
    simp only [hm0, ↓reduceIte]; sym_branch hbr
    · exfalso; exact hx22_nz (beq_iff_eq.mp hbr)
    · exact reaches_perm_tail
        (no_hdr_cleanup_4b0_reaches hpl hcode deps sp0 hdrFullPtr hdrFullCap hdrFull dec' pa sa stackCap macPtr mac
          hsp_al hdec_bnd hmac_nz hhdr_le hhdr_cap hhdr_nz hhdr_bnd hsn_dealloc hsn_drop R hsp hx23 hx20 hx21
          fun rb' pa' hsp' hsimd' hpa' => hcont rb' pa' hsp' ((SimdEq.refl rb).step_simd hsimd') hpa') (by sep_perm)

end NoHdrCleanup

end LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrBase
