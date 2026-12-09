/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredModelTraces -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase
public import Mathlib.Tactic.Basic
public import Symbolic.Proofs.Swarm.COMPOSED.CompPresBob -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp -- proof-setup: allow-public-import
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompPubInv
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra
import Symbolic.Proofs.Swarm.CREF.Prelude
import DyLeanLemmas.DY.Bytes.AttackerKnowledge

/-!
# MAC and KDF Safety Invariant

Defines `MacKdfSafeTR` and `MacKdfInv` over the composed state machine by instantiating
`SafeCoreBase`, proves reachability across all protocol transitions, and derives symbolic MAC and
KDF inversion lemmas (`macKdfSafe_tr_trunc8_inv`, `macKdfSafe_tr_kdfExtract_inv`).
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1

cref_open
open DY DY.Comparse DY.DiffieHellman
open DY.Libsignal.TripleRatchet
open DY.Libsignal.TripleRatchet (RecvChain SessionInfo KeyDir KeyComponent createChain
  consumeMessageKey computeMac setRecvChain findRecvChain recvChainFor hmac kdfCk chainKeyAt lit
  litByte messageVersion x25519LowOrder maxReceiverChains)
open DY.Libsignal.PQXDH (PQXDHState PQXDHEvent HandshakeKeys BundleHandles BobKeyHandles
  PreKeyMsgHandles pqxdhKdf pqxdhLabel)
open Symbolic.Swarm.COMPOSED.CompInv
open Symbolic.Swarm.COMPOSED
open Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

abbrev ReachableTrace (T : ExecTrace) : Prop := T.Reachable DY.Libsignal.Composed.reachability

/-! ## Input validity and `MacKdfSafeTR` -/

@[expose] def TruncInputValidTR (T : ExecTrace) (inp : DY.Bytes) : Prop := inp.AttackerKnows T ∨
  ∃ pqSalt seed myIk peerIk a ns pn m pqMsg, inp = hmac (trMsgKeys pqSalt seed).macKey
      (Concat.concat myIk (Concat.concat peerIk (trHonestWireMsg (dhPk a) ns pn
          (SymEnc.symEnc (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv m) pqMsg)))

@[expose] def IsRatchetOrPqxdhBlock23 (b1 i : DY.Bytes) : Prop :=
  i = Concat.concat b1 (Concat.concat (lit "WhisperRatchet") (litByte 2)) ∨
  i = Concat.concat b1 (Concat.concat pqxdhLabel (litByte 2)) ∨
  i = Concat.concat b1 (Concat.concat pqxdhLabel (litByte 3))

@[expose] def KdfInputValidTR (T : ExecTrace) (s i : DY.Bytes) : Prop := (s.AttackerKnows T ∧ i.AttackerKnows T) ∨
  (i = litByte 0x01 ∧ ∃ j ses pk n rIdx src,
      T.EventLoggedAt (TREvent.SkippedKeyStored ses pk n (KdfExtract.kdfExtract s i) rIdx src) j) ∨
  i = litByte 0x02 ∨
  i = Concat.concat (lit "WhisperRatchet") (litByte 1) ∨
  ∃ b1, IsRatchetOrPqxdhBlock23 b1 i

theorem KdfInputValidTR.mono {T T' : ExecTrace} (hle : T ≤ T') {s i : DY.Bytes}
    (h : KdfInputValidTR T s i) : KdfInputValidTR T' s i := by
  rcases h with ⟨hs, hi⟩ | ⟨h01, j, ses, pk, n, rIdx, src, hev⟩ | h02 | hwr1 | hwr2
  · exact .inl ⟨DY.Bytes.AttackerKnows_le s T T' hle hs, DY.Bytes.AttackerKnows_le i T T' hle hi⟩
  · exact .inr (.inl ⟨h01, j, ses, pk, n, rIdx, src, evAt_mono hle hev⟩)
  · exact .inr (.inr (.inl h02))
  · exact .inr (.inr (.inr (.inl hwr1)))
  · exact .inr (.inr (.inr (.inr hwr2)))

theorem TruncInputValidTR.mono {T T' : ExecTrace} (hle : T ≤ T') {inp : DY.Bytes}
    (h : TruncInputValidTR T inp) : TruncInputValidTR T' inp :=
  h.imp (DY.Bytes.AttackerKnows_le inp T T' hle) id

abbrev macKdfSafeTRSpec : SafeSpec where
  PKdf := KdfInputValidTR
  PTrunc := TruncInputValidTR
  kdf_mono hle h := h.mono hle
  trunc_mono hle h := h.mono hle
  kdf_ak hs hi := .inl ⟨hs, hi⟩
  trunc_ak hm := .inl hm

abbrev MacKdfSafeTR : ExecTrace → DY.Bytes → Prop := SafeTerm macKdfSafeTRSpec
abbrev MacKdfInv : ExecTrace → Prop := SafeInv macKdfSafeTRSpec
def AGTR (T : ExecTrace) (b : DY.Bytes) : Prop := b.AttackerKnows T ∧ MacKdfSafeTR T b

theorem macKdfSafeTR_kdfExtract_iff {T : ExecTrace} (s i : DY.Bytes) :
    MacKdfSafeTR T (KdfExtract.kdfExtract s i) ↔ KdfInputValidTR T s i :=
  safeTerm_kdfExtract_iff s i

theorem macKdfSafeTR_trunc8_iff {T : ExecTrace} (inp : DY.Bytes) :
    MacKdfSafeTR T (Trunc.trunc8 inp) ↔ TruncInputValidTR T inp :=
  safeTerm_trunc8_iff inp

theorem truncInputValidTR_of_trunc8 {T : ExecTrace} {inp : DY.Bytes}
    (h : MacKdfSafeTR T (Trunc.trunc8 inp)) : TruncInputValidTR T inp :=
  (safeTerm_trunc8_iff inp).mp h

theorem MacKdfSafeTR.mono {T T' : ExecTrace} (hle : T ≤ T') {b : DY.Bytes}
    (h : MacKdfSafeTR T b) : MacKdfSafeTR T' b :=
  SafeTerm.mono h hle

theorem agtr_closed_under_attackerKnowledge (T : ExecTrace) :
    SubAttackerKnowledge.Implies AttackerKnowledge.attackerKnowledge (AGTR T) :=
  closed_under_attackerKnowledge_of_safeAGOps (safeTerm_safeAGOps macKdfSafeTRSpec T)

theorem attackerKnows_imp_macKdfSafeTR {T : ExecTrace}
    (hbase : ∀ b : DY.Bytes, T.BaseAttackerKnows b → MacKdfSafeTR T b)
    {b : DY.Bytes} (hAK : b.AttackerKnows T) : MacKdfSafeTR T b :=
  attackerKnows_imp_safeTerm hbase hAK

theorem macKdfSafeTR_kdfCk_fst (T : ExecTrace) (ck : DY.Bytes) :
    MacKdfSafeTR T (kdfCk ck).1 := .kdfExtract (.inr (.inr (.inl rfl)))

theorem macKdfSafeTR_kdfCk_snd (T : ExecTrace) (ck : DY.Bytes)
    (h : ∃ j ses pk n rIdx src, T.EventLoggedAt (TREvent.SkippedKeyStored ses pk n (kdfCk ck).2 rIdx src) j) :
    MacKdfSafeTR T (kdfCk ck).2 := .kdfExtract (.inr (.inl ⟨rfl, h⟩))

theorem macKdfSafeTR_createChain_fst (T : ExecTrace) (rk pk sk : DY.Bytes) :
    MacKdfSafeTR T (createChain rk pk sk).1 := .kdfExtract (.inr (.inr (.inr (.inl rfl))))

theorem macKdfSafeTR_createChain_snd (T : ExecTrace) (rk pk sk : DY.Bytes) :
    MacKdfSafeTR T (createChain rk pk sk).2 := .kdfExtract (.inr (.inr (.inr (.inr ⟨_, .inl rfl⟩))))

theorem macKdfSafeTR_pqxdhKdf_ck (T : ExecTrace) (ikm : DY.Bytes) :
    MacKdfSafeTR T (pqxdhKdf ikm).ck := .kdfExtract (.inr (.inr (.inr (.inr ⟨_, .inr (.inl rfl)⟩))))

theorem macKdfSafeTR_pqxdhKdf_pqr (T : ExecTrace) (ikm : DY.Bytes) :
    MacKdfSafeTR T (pqxdhKdf ikm).pqr := .kdfExtract (.inr (.inr (.inr (.inr ⟨_, .inr (.inr rfl)⟩))))

theorem macKdfSafeTR_chainKeyAt (T : ExecTrace) {ck0 : DY.Bytes} (h0 : MacKdfSafeTR T ck0) :
    ∀ n : Nat, MacKdfSafeTR T (chainKeyAt ck0 n) :=
  safeTerm_chainKeyAt_of_kdf (macKdfSafeTR_kdfCk_fst T) h0

theorem parseTrSignalMsg_pqRatchet_safe {T : ExecTrace} {t : DY.Bytes} {msg : TRSignalMsg}
    (ht : MacKdfSafeTR T t) (hparse : parseTrSignalMsg t = some msg) : MacKdfSafeTR T msg.pqRatchet :=
  parseTrSignalMsg_pqRatchet_safeTerm ht hparse

private theorem macKdfReachSpec : SafeReachSpec macKdfSafeTRSpec where
  pqxdh_pqr := macKdfSafeTR_pqxdhKdf_pqr
  encrypt_mac := fun _ _ _ _ _ _ _ hwire hmac _ => by
    rw [hmac, hwire]; exact .trunc8 (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩)
  expose_rk hinv hst _ := by
    obtain ⟨_, _, _, _, _, _, _, ⟨r, p, s, hrk⟩, _, _⟩ := hinv.trStOK _ _ _ hst
    rw [hrk]; exact macKdfSafeTR_createChain_fst _ r p s
  expose_cks hinv hst _ := by
    obtain ⟨_, _, _, _, _, _, _, _, ⟨rkC, pk, sk, n, _, hcks⟩, _⟩ := hinv.trStOK _ _ _ hst
    rw [hcks]; exact macKdfSafeTR_chainKeyAt _ (macKdfSafeTR_createChain_snd _ rkC pk sk) n
  expose_ckr hinv hst hmem _ := by
    obtain ⟨_, _, _, hkeys, _, _, _, _, _, hrecv⟩ := hinv.trStOK _ _ _ hst
    obtain ⟨ikm, hikm⟩ := CompInv.CompPubInv.handshakeKeysAt_eq_pqxdhKdf hinv hkeys
    rcases hrecv _ hmem with ⟨_, _, hck⟩ | ⟨n, _, _, hck⟩ | ⟨rkC, pk', sk', n, _, hck⟩
    · rw [hck, hikm]; exact macKdfSafeTR_pqxdhKdf_ck _ ikm
    · rw [hck, hikm]; exact macKdfSafeTR_chainKeyAt _ (macKdfSafeTR_pqxdhKdf_ck _ ikm) (n + 1)
    · rw [hck]; exact macKdfSafeTR_chainKeyAt _ (macKdfSafeTR_createChain_snd _ rkC pk' sk') n
  expose_skipped := fun {_ _ _ _ seed _ _ _ _} hinv hev hle => by
    obtain ⟨_, _, _, _, hseed⟩ := hinv.skipOK _ _ _ _ _ _ _ hev
    have hshape : ∃ c, seed = (kdfCk c).2 := by rcases hseed with ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> exact ⟨_, rfl⟩
    obtain ⟨c, rfl⟩ := hshape
    exact macKdfSafeTR_kdfCk_snd _ c ⟨_, _, _, _, _, _, evAt_mono hle hev⟩

theorem macKdfInv_nil : MacKdfInv Trace.nil := safeInv_nil macKdfSafeTRSpec

theorem macKdfInv_of_reachable {tr : ExecTrace} (hr : ReachableTrace tr) : MacKdfInv tr :=
  safeInv_of_reachable macKdfReachSpec hr

theorem macKdfSafeTR_of_attackerKnows_reachable {T : ExecTrace} (hT : ReachableTrace T)
    {b : DY.Bytes} (hAK : b.AttackerKnows T) : MacKdfSafeTR T b :=
  safeTerm_of_attackerKnows_reachable macKdfReachSpec hT hAK

theorem kdfInputValidTR_of_attackerKnows_reachable {T : ExecTrace} (hT : ReachableTrace T)
    {s i : DY.Bytes} (h : (KdfExtract.kdfExtract s i).AttackerKnows T) : KdfInputValidTR T s i :=
  (safeTerm_kdfExtract_iff s i).mp (macKdfSafeTR_of_attackerKnows_reachable hT h)

/-! ## Symbolic MAC inversion -/

theorem IsRatchetOrPqxdhBlock23.ne_kdfExtract {b1 s m : DY.Bytes}
    (h : IsRatchetOrPqxdhBlock23 b1 (KdfExtract.kdfExtract s m)) : False := by
  rcases h with h | h | h <;> exact kdfExtract_ne_concat s m _ _ h

theorem IsRatchetOrPqxdhBlock23.ne_literal {b1 : DY.Bytes} {bs : ByteArray}
    (h : IsRatchetOrPqxdhBlock23 b1 (Literal.literalToBytes bs)) : False := by
  rcases h with h | h | h <;> exact concat_ne_literal _ _ bs h.symm

theorem IsRatchetOrPqxdhBlock23.ne_whisperMessageKeys {b1 b1' : DY.Bytes} {n : UInt8}
    (h : IsRatchetOrPqxdhBlock23 b1 (Concat.concat b1' (Concat.concat (lit "WhisperMessageKeys") (litByte n)))) :
    False := by
  rcases h with h | h | h
  · exact Ne.symm CompTermAlgebra.lit_whisperRatchet_ne_whisperMessageKeys (concat_inj (concat_inj h).2).1
  · exact Ne.symm CompTermAlgebra.pqxdhLabel_ne_whisperMessageKeys (concat_inj (concat_inj h).2).1
  · exact Ne.symm CompTermAlgebra.pqxdhLabel_ne_whisperMessageKeys (concat_inj (concat_inj h).2).1

theorem IsRatchetOrPqxdhBlock23.ne_trWireMsg {b1 l1 l2 : DY.Bytes} {x : TrWire.TrWireMsg.SubF DY.Bytes}
    (h : IsRatchetOrPqxdhBlock23 b1 (Concat.concat l1 (Concat.concat l2 x.pack))) : False := by
  rcases h with h | h | h <;> exact trWireMsg_pack_ne_literal x _ (concat_inj (concat_inj h).2).2

theorem parseTrSignalMsg_unpack {t : DY.Bytes} {msg : TRSignalMsg} (h : parseTrSignalMsg t = some msg) :
    ∃ x : TrWire.TrWireMsg.SubF DY.Bytes, Concat.split t (t.length - Trunc.trunc8Length) = some (msg.wire, msg.mac) ∧
      TrWire.trWireMsgFields? msg.wire = some x ∧ msg.wire = x.pack ∧
      msg.ratchetKey = x.senderRatchetKey ∧ msg.ciphertext = x.ciphertext ∧ msg.pqRatchet = x.pqRatchet := by
  unfold parseTrSignalMsg at h; simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at h
  rcases h with ⟨⟨wire, mac⟩, hsplit, x, hx, rfl⟩; dsimp only at hx ⊢
  exact ⟨x, hsplit, hx, TrWire.trWireMsg_of_fields? hx, rfl, rfl, rfl⟩

theorem macKdfSafe_tr_trunc8_inv (r₀ : ProtocolSetup) (ms : List Move) (inp₀ : DY.Bytes)
    (hreach : (runTraceMoves r₀ ms).Reachable DY.Libsignal.Composed.reachability)
    (hknows : (Trunc.trunc8 inp₀).AttackerKnows (runTraceMoves r₀ ms)) :
    TruncInputValidTR (runTraceMoves r₀ ms) inp₀ :=
  truncInputValidTR_of_trunc8 (macKdfSafeTR_of_attackerKnows_reachable hreach hknows)

theorem macKdfSafe_tr_kdfExtract_inv (r₀ : ProtocolSetup) (ms : List Move) (s i : DY.Bytes)
    (hreach : (runTraceMoves r₀ ms).Reachable DY.Libsignal.Composed.reachability)
    (hknows : (KdfExtract.kdfExtract s i).AttackerKnows (runTraceMoves r₀ ms)) :
    KdfInputValidTR (runTraceMoves r₀ ms) s i :=
  kdfInputValidTR_of_attackerKnows_reachable hreach hknows

end Symbolic.Swarm.CREF.TR.G1
