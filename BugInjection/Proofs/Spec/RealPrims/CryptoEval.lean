/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.ElfBinding
public import BugInjection.Proofs.Spec.RealPrims.KyberEval -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.CompHooks0Guard -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealX25519 -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep
import BugInjection.Proofs.Spec.Common443.CompMemoInjGt
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse

/-!
# Real-Primitive Cryptographic Evaluators and `gamma'` / `gamma` Bridges

Provides continuation-forced computable evaluators for the linked ELF's real primitives
(`hmacSha256Fast`, `hkdfExtractFast`, `hkdfBlock1Fast`, `hkdfBlock2Fast`, `hkdfBlock3Fast`,
`aesCbcEncryptFast`, `aesCbcDecryptFast`, `x25519PubBytesFast`, `x25519DhBytesFast`) and exact
`gamma'` (`bytes`, `shape`, `memo`) and `gamma` reduction theorems under `RealPrimsMatch interp`
across all non-SPQR `DY.Bytes` constructors.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.RealPrims.CryptoEval

open DY.Libsignal.Composed
open ByteSpecs (hmacWith)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoGames.AES256 (aes256Dec aes256Enc)
open CryptoGames.CBC (bytesToBlock)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (aesCbcDecrypt aesCbcEncrypt)
open CryptoVerification.LibsignalSpqrV1 (sha256Compress)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement
  (aesCbcDecryptSymbol aesCbcEncryptSymbol sha256CompressFunction torsionShift
   x25519AgreementSymbol x25519PublicKeySymbol)
open DY.Libsignal.PQXDH.Refinement (kyberDecapsSymbol kyberEncapsSymbol)
open DY.Libsignal.Composed.Refinement
  (ConcretizedTerm Ghost OpaqueSymbolSemantics ProtocolSetup clamp concretizeAll concretizeConcat
   concretizeDh concretizeDhPk concretizeKdf concretizeKemEncap concretizeKemPk concretizeKemRej
   concretizeKemSS concretizeLit concretizeRandom concretizeSign concretizeSym concretizeTrWire
   concretizeTrunc concretizeVariant concretizeVk gamma gamma' kyberDecapsBytes kyberEncapsBytes
   litOf node ofByteArray opaqueNode randTerm trWireBytes variantBytes)
open DY.Libsignal.Composed.Refinement.Cli
  (ElfGuard.vec32 ExternContractsHoldCli RealPrimsMatch realCliHooks)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard
  (hmacPureFast hmacPureFast_eq hmacPureFast_eq_fast hmacPureFast_length leBytes_bytesToNat
   sha256CompressFast sha256CompressTabled sha256CompressTabled_eq_spqr witnessSha256Rows)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealX25519
  (x25519DhFast x25519DhFast_eq_ref x25519PubFast x25519PubFast_eq_ref)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval
  (defaultKyberFuel kyber1024DecapsBounded kyber1024DecapsVec_eq_of_bounded
   kyber1024EncapsBounded kyber1024EncapsVec_eq_of_bounded)

/-! ## 1. Continuation-Forced Real Primitive Evaluators & Soundness -/

private def rowCertOkFast (r : Nat × Nat × Nat) : Bool :=
  DY.Libsignal.Refinement.shaStateBytes
    (sha256CompressFast (DY.Libsignal.Refinement.shaStateOfBytes
      (DY.Libsignal.Composed.Refinement.leBytes 32 r.1))
      (DY.Libsignal.Composed.Refinement.leBytes 64 r.2.1)) ==
    DY.Libsignal.Composed.Refinement.leBytes 32 r.2.2

private theorem witnessSha256Rows_ok_fast : witnessSha256Rows.all rowCertOkFast = true := by
  decide +kernel

theorem sha256CompressFast_eq_tabled : sha256CompressFast = sha256CompressTabled := by
  funext st blk
  unfold sha256CompressTabled
  dsimp only
  split_ifs with hlen
  · obtain ⟨hl1, hl2⟩ := (Bool.and_eq_true _ _).mp hlen
    have hst_len : (DY.Libsignal.Refinement.shaStateBytes st).length = 32 := beq_iff_eq.mp hl1
    have hblk_len : blk.length = 64 := beq_iff_eq.mp hl2
    cases hfind : witnessSha256Rows.find?
        (fun r => (r.1 == Symbolic.BugInjection.Proofs.CliExec.CompHooks0.Interp0.bytesToNat
            (DY.Libsignal.Refinement.shaStateBytes st)) &&
          (r.2.1 == Symbolic.BugInjection.Proofs.CliExec.CompHooks0.Interp0.bytesToNat blk)) with
    | none => rfl
    | some r =>
      rcases r with ⟨rSt, rBlk, rOut⟩
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      obtain ⟨he1, he2⟩ := (Bool.and_eq_true _ _).mp hpred
      have hcert := List.all_eq_true.mp witnessSha256Rows_ok_fast (rSt, rBlk, rOut) hmem
      unfold rowCertOkFast at hcert
      dsimp only at he1 he2 hcert ⊢
      have hst_eq : DY.Libsignal.Refinement.shaStateOfBytes
          (DY.Libsignal.Composed.Refinement.leBytes 32 rSt) = st := by
        rw [beq_iff_eq.mp he1, ← hst_len, leBytes_bytesToNat,
            DY.Libsignal.Composed.Refinement.Cli.shaStateOfBytes_shaStateBytes]
      have hblk_eq : DY.Libsignal.Composed.Refinement.leBytes 64 rBlk = blk := by
        rw [beq_iff_eq.mp he2, ← hblk_len, leBytes_bytesToNat]
      rw [hst_eq, hblk_eq] at hcert
      have hout := congrArg DY.Libsignal.Refinement.shaStateOfBytes (beq_iff_eq.mp hcert)
      rw [DY.Libsignal.Composed.Refinement.Cli.shaStateOfBytes_shaStateBytes] at hout
      exact hout
  · rfl

theorem sha256CompressFast_eq_spqr : sha256CompressFast = sha256Compress :=
  sha256CompressFast_eq_tabled.trans sha256CompressTabled_eq_spqr

/-- Forced real HMAC-SHA-256 (`HKDF-Extract`) using pure-`Nat` streaming `hmacPureFast`. -/
@[expose] def hmacSha256Fast (key msg : HwBytes) : HwBytes :=
  forceListBV8 key fun k =>
  forceListBV8 msg fun m =>
  forceListBV8 (hmacPureFast k m) id

theorem hmacSha256Fast_eq_hmacWith (key msg : HwBytes) :
    hmacSha256Fast key msg = hmacWith sha256CompressFast key msg := by
  unfold hmacSha256Fast
  simp only [forceListBV8_eq, id_eq, hmacPureFast_eq_fast]

theorem hmacSha256Fast_length (key msg : HwBytes) :
    (hmacSha256Fast key msg).length = 32 := by
  unfold hmacSha256Fast
  simp only [forceListBV8_eq, id_eq, hmacPureFast_length]

abbrev hkdfExtractFast : HwBytes → HwBytes → HwBytes := hmacSha256Fast

@[expose] def hkdfBlock1Fast (prk info : HwBytes) : HwBytes :=
  hmacSha256Fast prk (info ++ [1#8])

@[expose] def hkdfBlock2Fast (prk info : HwBytes) : HwBytes :=
  forceListBV8 (hkdfBlock1Fast prk info) fun t1 =>
  hmacSha256Fast prk (t1 ++ (info ++ [2#8]))

@[expose] def hkdfBlock3Fast (prk info : HwBytes) : HwBytes :=
  forceListBV8 (hkdfBlock2Fast prk info) fun t2 =>
  hmacSha256Fast prk (t2 ++ (info ++ [3#8]))

/-- Forced real AES-256-CBC PKCS#7 encryption (`aes256Enc`). -/
@[expose] def aesCbcEncryptFast (k iv pt : HwBytes) : HwBytes :=
  forceListBV8 k fun k =>
  forceListBV8 (iv.take 16) fun iv16 =>
  forceListBV8 pt fun pt =>
  forceListBV8 (aesCbcEncrypt aes256Enc (bytesToKey32 k) (bytesToBlock iv16) pt) id

/-- Forced real AES-256-CBC PKCS#7 decryption (`aes256Dec`). -/
@[expose] def aesCbcDecryptFast (k iv ct : HwBytes) : Option HwBytes :=
  forceListBV8 k fun k =>
  forceListBV8 (iv.take 16) fun iv16 =>
  forceListBV8 ct fun ct =>
  match aesCbcDecrypt aes256Dec (bytesToKey32 k) (bytesToBlock iv16) ct with
  | some pt => some (forceListBV8 pt id)
  | none => none

/-- Forced real RFC 7748 X25519 public-key derivation on a clamped 32-byte scalar. -/
@[expose] def x25519PubBytesFast (s : HwBytes) : HwBytes :=
  forceListBV8 (clamp s) fun sc =>
  forceListBV8 (x25519PubFast (ElfGuard.vec32 sc)).toList id

/-- Forced real RFC 7748 X25519 Diffie-Hellman agreement on a clamped 32-byte scalar and 32-byte point. -/
@[expose] def x25519DhBytesFast (s p : HwBytes) : HwBytes :=
  forceListBV8 (clamp s) fun sc =>
  forceListBV8 p fun p =>
  forceListBV8 (x25519DhFast (ElfGuard.vec32 sc) (ElfGuard.vec32 p)).toList id

theorem sha256CompressFunction_real_eq {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) :
    sha256CompressFunction interp = sha256CompressFast :=
  hReal.1.symm.trans sha256CompressFast_eq_spqr.symm

theorem hmacSha256Fast_eq_real {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) (key msg : HwBytes) :
    hmacWith (sha256CompressFunction interp) key msg = hmacSha256Fast key msg := by
  rw [hmacSha256Fast_eq_hmacWith, sha256CompressFunction_real_eq hReal]

theorem clamp_length_of_32 {s : HwBytes} (hs : s.length = 32) :
    (clamp s).length = 32 := by
  simp [clamp, hs]

private theorem vec32_toList_of_32 {b : HwBytes} (hb : b.length = 32) :
    (ElfGuard.vec32 b).toList = b := by
  simp [ElfGuard.vec32, hb]

theorem interp_x25519Pub_real {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) {s : HwBytes} (hs : s.length = 32) :
    (interp x25519PublicKeySymbol [clamp s]).getD [] = x25519PubBytesFast s := by
  have hcl : (clamp s).length = 32 := clamp_length_of_32 hs
  have hv := vec32_toList_of_32 hcl
  have hpub := hReal.2.2.2.2.1 (ElfGuard.vec32 (clamp s))
  rw [hv] at hpub
  unfold x25519PubBytesFast
  simp only [forceListBV8_eq, id_eq, hpub, Option.getD_some]
  change (CryptoGames.RFC7748.x25519PubFromSecretRef _).toList = _
  rw [← x25519PubFast_eq_ref]

theorem x25519PubBytesFast_length (s : HwBytes) :
    (x25519PubBytesFast s).length = 32 := by
  unfold x25519PubBytesFast
  simp only [forceListBV8_eq, id_eq, List.Vector.toList_length]

theorem interp_x25519Dh_real {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) {s p : HwBytes}
    (hs : s.length = 32) (hp : p.length = 32) :
    (interp x25519AgreementSymbol [clamp s, p]).getD [] = x25519DhBytesFast s p := by
  have hcl : (clamp s).length = 32 := clamp_length_of_32 hs
  have hvs := vec32_toList_of_32 hcl
  have hvp := vec32_toList_of_32 hp
  have hdh := hReal.2.2.2.1 (ElfGuard.vec32 (clamp s)) (ElfGuard.vec32 p)
  rw [hvs, hvp] at hdh
  unfold x25519DhBytesFast
  simp only [forceListBV8_eq, id_eq, hdh, Option.getD_some]
  change (CryptoGames.RFC7748.x25519Ref _ _).toList = _
  rw [← x25519DhFast_eq_ref]

theorem x25519DhBytesFast_length (s p : HwBytes) :
    (x25519DhBytesFast s p).length = 32 := by
  unfold x25519DhBytesFast
  simp only [forceListBV8_eq, id_eq, List.Vector.toList_length]

theorem interp_aesEnc_real {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) {k iv pt : HwBytes}
    (hk : k.length = 32) (hiv : 16 ≤ iv.length) :
    (interp aesCbcEncryptSymbol [pt, k, iv.take 16]).getD [] = aesCbcEncryptFast k iv pt := by
  have hiv16 : (iv.take 16).length = 16 := by simp [Nat.min_eq_left hiv]
  have henc := hReal.2.1 pt k (iv.take 16) hk hiv16
  unfold aesCbcEncryptFast
  simp only [forceListBV8_eq, id_eq, henc, Option.getD_some]
  rfl

theorem interp_aesDec_real {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) {k iv ct : HwBytes}
    (hk : k.length = 32) (hiv : iv.length = 16) :
    interp aesCbcDecryptSymbol [ct, k, iv] = aesCbcDecryptFast k iv ct := by
  have hdec := hReal.2.2.1 ct k iv hk hiv
  have htake : iv.take 16 = iv := List.take_of_length_le (Nat.le_of_eq hiv)
  unfold aesCbcDecryptFast
  simp only [forceListBV8_eq, id_eq, htake]
  rw [hdec]
  change aesCbcDecrypt aes256Dec (bytesToKey32 k) (bytesToBlock iv) ct = _
  cases aesCbcDecrypt aes256Dec (bytesToKey32 k) (bytesToBlock iv) ct <;> rfl

theorem interp_kyberEncaps_real_of_bounded {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) {maxExtra : Nat} {pk e ct ss : HwBytes}
    (hpk : pk.length = 1568) (he : e.length = 32)
    (hb : kyber1024EncapsBounded maxExtra pk e = some (ct, ss)) :
    interp kyberEncapsSymbol [pk, e] = some (ct ++ ss) ∧ ct.length = 1568 ∧ ss.length = 32 := by
  let pkV : List.Vector (BitVec 8) 1568 := ⟨pk, hpk⟩
  let eV : List.Vector (BitVec 8) 32 := ⟨e, he⟩
  obtain ⟨hct, hss⟩ := kyber1024EncapsVec_eq_of_bounded pkV eV hb
  have henc := hReal.2.2.2.2.2.1 pkV eV
  change interp kyberEncapsSymbol [pk, e] =
    some ((CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList ++
          (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList) at henc
  have hct_len : ct.length = 1568 := by rw [← hct, List.Vector.toList_length]
  have hss_len : ss.length = 32 := by rw [← hss, List.Vector.toList_length]
  rw [hct, hss] at henc
  exact ⟨henc, hct_len, hss_len⟩

theorem kyberEncapsBytes_real_of_bounded {interp : ExternInterpretation} {r : ProtocolSetup}
    (hReal : RealPrimsMatch interp) {maxExtra : Nat} {e ct ss : HwBytes}
    (hpk : (r.opaqueBytes r.pqpkPubTerm).length = 1568) (he : e.length = 32)
    (hb : kyber1024EncapsBounded maxExtra (r.opaqueBytes r.pqpkPubTerm) e = some (ct, ss)) :
    kyberEncapsBytes interp r e = some (ct, ss) := by
  obtain ⟨henc, hct_len, _⟩ := interp_kyberEncaps_real_of_bounded hReal hpk he hb
  unfold kyberEncapsBytes
  rw [henc]
  simp [List.take_left' hct_len, List.drop_left' hct_len]

theorem kyberDecapsBytes_real_of_bounded {interp : ExternInterpretation} {r : ProtocolSetup}
    (hReal : RealPrimsMatch interp) {maxExtra : Nat} {ct ss : HwBytes}
    (hsk : (r.kyberSecB.drop 1).length = 3168) (hct : ct.length = 1568)
    (hb : kyber1024DecapsBounded maxExtra (r.kyberSecB.drop 1) ct = some ss) :
    kyberDecapsBytes interp r ct = some ss := by
  let skV : List.Vector (BitVec 8) 3168 := ⟨r.kyberSecB.drop 1, hsk⟩
  let ctV : List.Vector (BitVec 8) 1568 := ⟨ct, hct⟩
  have hss := kyber1024DecapsVec_eq_of_bounded skV ctV hb
  have hdec := hReal.2.2.2.2.2.2 skV ctV
  unfold kyberDecapsBytes
  change interp kyberDecapsSymbol [r.kyberSecB.drop 1, ct] =
    some (CryptoGames.MLKEM.kyber1024DecapsVec skV ctV).toList at hdec
  rw [hdec, hss]

/-! ## 2. Exact `gamma'` and `gamma` Reduction Lemmas -/

theorem gamma'_randTerm_nz (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {ts sz : Nat} (hsz : sz ≠ 0) :
    gamma' interp S g (randTerm ts sz) =
      node (g.σ ts sz) (randTerm ts sz) (randTerm ts sz) [] := by
  unfold gamma' randTerm
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interp S g)]
  simp [concretizeRandom, hsz]

theorem gamma'_randTerm_zero (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ts : Nat) :
    gamma' interp S g (randTerm ts 0) = { bytes := [], shape := litOf [], memo := [] } := by
  unfold gamma' randTerm
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interp S g)]
  simp [concretizeRandom]

theorem gamma_randTerm_nz (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {ts sz : Nat} (hsz : sz ≠ 0) :
    gamma interp S g (randTerm ts sz) = g.σ ts sz := by
  unfold gamma; rw [gamma'_randTerm_nz interp S g hsz]; rfl

theorem gamma'_literalToBytes (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (b : ByteArray) :
    gamma' interp S g (DY.Literal.literalToBytes b) =
      node (ofByteArray b) (DY.Literal.literalToBytes b) (DY.Literal.literalToBytes b) [] := by
  unfold gamma'
  change ((({ lit := b } : DY.Literal.Literal.SubF DY.Bytes).pack).rec
    (concretizeAll interp S g)) = _
  rw [DY.Bytes.rec_eq concretizeLit (concretizeAll interp S g)]
  rfl

theorem gamma'_litOf (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (v : HwBytes) :
    gamma' interp S g (litOf v) = node v (litOf v) (litOf v) [] := by
  have hv : (gamma' interp S g (litOf v)).bytes = v :=
    Symbolic.Swarm.CREF.TR.RecvRep.gamma_litOf interp S g v
  unfold gamma' litOf at hv ⊢
  rw [DY.Bytes.rec_eq concretizeLit (concretizeAll interp S g)] at hv ⊢
  dsimp only [concretizeLit, node] at hv ⊢
  rw [hv]

theorem gamma_litOf_eq (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (v : HwBytes) :
    gamma interp S g (litOf v) = v :=
  Symbolic.Swarm.CREF.TR.RecvRep.gamma_litOf interp S g v

theorem gamma'_concat (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (a b : DY.Bytes) :
    gamma' interp S g (DY.Concat.concat a b) =
      let la := gamma' interp S g a
      let lb := gamma' interp S g b
      node (la.bytes ++ lb.bytes) (DY.Concat.concat a b) (DY.Concat.concat la.shape lb.shape)
        [la, lb] := by
  unfold gamma'
  change ((({ lhs := a, rhs := b } : DY.Concat.Concat.SubF DY.Bytes).pack).rec
    (concretizeAll interp S g)) = _
  rw [DY.Bytes.rec_eq concretizeConcat (concretizeAll interp S g)]
  rfl

theorem gamma_concat (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (a b : DY.Bytes) :
    gamma interp S g (DY.Concat.concat a b) = gamma interp S g a ++ gamma interp S g b := by
  unfold gamma; rw [gamma'_concat]; rfl

theorem gamma'_dhPk_real {interp : ExternInterpretation} (S : OpaqueSymbolSemantics) (g : Ghost)
    (hReal : RealPrimsMatch interp) {sk : DY.Bytes}
    (hsk : (gamma interp S g sk).length = 32) :
    gamma' interp S g (DY.DiffieHellman.dhPk sk) =
      let s := gamma' interp S g sk
      node (x25519PubBytesFast s.bytes) (DY.DiffieHellman.dhPk sk)
        (DY.DiffieHellman.dhPk s.shape) [s] := by
  unfold gamma'
  change ((({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack).rec
    (concretizeAll interp S g)) = _
  rw [DY.Bytes.rec_eq (concretizeDhPk interp) (concretizeAll interp S g)]
  dsimp only [concretizeDhPk]
  change node ((interp x25519PublicKeySymbol [clamp (gamma interp S g sk)]).getD []) _ _ _ = _
  rw [interp_x25519Pub_real hReal hsk]
  rfl

theorem gamma_dhPk_real {interp : ExternInterpretation} (S : OpaqueSymbolSemantics) (g : Ghost)
    (hReal : RealPrimsMatch interp) {sk : DY.Bytes}
    (hsk : (gamma interp S g sk).length = 32) :
    gamma interp S g (DY.DiffieHellman.dhPk sk) = x25519PubBytesFast (gamma interp S g sk) := by
  unfold gamma; rw [gamma'_dhPk_real S g hReal hsk]; rfl

theorem gamma'_dh_pack_real {interp : ExternInterpretation} (S : OpaqueSymbolSemantics) (g : Ghost)
    (hReal : RealPrimsMatch interp) {pk sk : DY.Bytes}
    (hpk : (gamma interp S g pk).length = 32) (hsk : (gamma interp S g sk).length = 32) :
    gamma' interp S g (({ pk := pk, sk := sk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack) =
      let p := gamma' interp S g pk
      let s := gamma' interp S g sk
      node (x25519DhBytesFast s.bytes p.bytes)
        (({ pk := pk, sk := sk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack)
        (({ pk := p.shape, sk := s.shape } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack) [p, s] := by
  unfold gamma'
  rw [DY.Bytes.rec_eq (concretizeDh interp) (concretizeAll interp S g)]
  dsimp only [concretizeDh]
  change node ((interp x25519AgreementSymbol
    [clamp (gamma interp S g sk), gamma interp S g pk]).getD []) _ _ _ = _
  rw [interp_x25519Dh_real hReal hsk hpk]
  rfl

/-- `gamma` of `DY.Libsignal.PQXDH.agree (dhPk sk2) sk1` under `ExternContractsHoldCli` and
`RealPrimsMatch` (order-independent via `x25519_agreement_commutes`!). -/
theorem gamma_agree_dhPk_real {interp : ExternInterpretation} (S : OpaqueSymbolSemantics)
    (g : Ghost) (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    {sk1 sk2 : DY.Bytes}
    (hsk1 : (gamma interp S g sk1).length = 32)
    (hsk2 : (gamma interp S g sk2).length = 32) :
    gamma interp S g (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk sk2) sk1) =
      x25519DhBytesFast (gamma interp S g sk1) (x25519PubBytesFast (gamma interp S g sk2)) := by
  have hnorm : DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk sk2) =
      DY.DiffieHellman.dhPk sk2 :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.x25519Key_dhPk_eq sk2
  unfold DY.X25519.agree
  rw [hnorm]
  dsimp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh, DY.DiffieHellman.instCanDHBytes]
  have hview : (DY.DiffieHellman.dhPk sk2).view? DY.DiffieHellman.DhPk.SubF =
      some ⟨sk2⟩ := DY.BytesView.view_pack _
  rw [hview]
  dsimp only
  have hpk1 : (gamma interp S g (({ sk := sk1 } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack)).length = 32 := by
    change (gamma interp S g (DY.DiffieHellman.dhPk sk1)).length = 32
    rw [gamma_dhPk_real S g hReal hsk1, x25519PubBytesFast_length]
  have hpk2 : (gamma interp S g (({ sk := sk2 } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack)).length = 32 := by
    change (gamma interp S g (DY.DiffieHellman.dhPk sk2)).length = 32
    rw [gamma_dhPk_real S g hReal hsk2, x25519PubBytesFast_length]
  split
  · unfold gamma
    rw [gamma'_dh_pack_real S g hReal hpk2 hsk1]
    dsimp only [node]
    change x25519DhBytesFast (gamma interp S g sk1)
      (gamma interp S g (DY.DiffieHellman.dhPk sk2)) = _
    rw [gamma_dhPk_real S g hReal hsk2]
    rfl
  · unfold gamma
    rw [gamma'_dh_pack_real S g hReal hpk1 hsk2]
    dsimp only [node]
    change x25519DhBytesFast (gamma interp S g sk2)
      (gamma interp S g (DY.DiffieHellman.dhPk sk1)) = _
    rw [gamma_dhPk_real S g hReal hsk1,
      ← interp_x25519Dh_real hReal hsk2 (x25519PubBytesFast_length _),
      ← interp_x25519Pub_real hReal hsk1,
      hc.1.x25519_agreement_commutes (clamp (gamma interp S g sk2)) (clamp (gamma interp S g sk1)),
      interp_x25519Pub_real hReal hsk2,
      interp_x25519Dh_real hReal hsk1 (x25519PubBytesFast_length _)]
    rfl

theorem gamma'_kdfExtract_real {interp : ExternInterpretation} (S : OpaqueSymbolSemantics)
    (g : Ghost) (hReal : RealPrimsMatch interp) (salt ikm : DY.Bytes) :
    gamma' interp S g (DY.KdfExtract.kdfExtract salt ikm) =
      let a := gamma' interp S g salt
      let b := gamma' interp S g ikm
      node (hmacSha256Fast a.bytes b.bytes) (DY.KdfExtract.kdfExtract salt ikm)
        (DY.KdfExtract.kdfExtract a.shape b.shape) [a, b] := by
  unfold gamma'
  change ((({ salt := salt, ikm := ikm } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack).rec
    (concretizeAll interp S g)) = _
  rw [DY.Bytes.rec_eq (concretizeKdf interp) (concretizeAll interp S g)]
  dsimp only [concretizeKdf]
  rw [hmacSha256Fast_eq_real hReal]
  rfl

theorem gamma_hmac_real {interp : ExternInterpretation} (S : OpaqueSymbolSemantics) (g : Ghost)
    (hReal : RealPrimsMatch interp) (k m : DY.Bytes) :
    gamma interp S g (DY.Libsignal.TripleRatchet.hmac k m) =
      hmacSha256Fast (gamma interp S g k) (gamma interp S g m) := by
  unfold gamma DY.Libsignal.TripleRatchet.hmac
  rw [gamma'_kdfExtract_real S g hReal]
  rfl

theorem gamma'_symEnc_real {interp : ExternInterpretation} (S : OpaqueSymbolSemantics) (g : Ghost)
    (hReal : RealPrimsMatch interp) {k iv m : DY.Bytes}
    (hk : (gamma interp S g k).length = 32) (hiv : 16 ≤ (gamma interp S g iv).length) :
    gamma' interp S g (DY.SymEnc.symEnc k iv m) =
      let ck := gamma' interp S g k
      let ci := gamma' interp S g iv
      let cm := gamma' interp S g m
      node (aesCbcEncryptFast ck.bytes ci.bytes cm.bytes) (DY.SymEnc.symEnc k iv m)
        (DY.SymEnc.symEnc ck.shape ci.shape cm.shape) [ck, ci, cm] := by
  unfold gamma'
  change ((({ key := k, iv := iv, msg := m } : DY.SymEnc.Enc.SubF DY.Bytes).pack).rec
    (concretizeAll interp S g)) = _
  rw [DY.Bytes.rec_eq (concretizeSym interp) (concretizeAll interp S g)]
  dsimp only [concretizeSym]
  change node ((interp aesCbcEncryptSymbol
    [gamma interp S g m, gamma interp S g k, (gamma interp S g iv).take 16]).getD []) _ _ _ = _
  rw [interp_aesEnc_real hReal hk hiv]
  rfl

theorem gamma_symEnc_real {interp : ExternInterpretation} (S : OpaqueSymbolSemantics) (g : Ghost)
    (hReal : RealPrimsMatch interp) {k iv m : DY.Bytes}
    (hk : (gamma interp S g k).length = 32) (hiv : 16 ≤ (gamma interp S g iv).length) :
    gamma interp S g (DY.SymEnc.symEnc k iv m) =
      aesCbcEncryptFast (gamma interp S g k) (gamma interp S g iv) (gamma interp S g m) := by
  unfold gamma; rw [gamma'_symEnc_real S g hReal hk hiv]; rfl

theorem gamma'_trunc8 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (a : DY.Bytes) :
    gamma' interp S g (DY.Trunc.trunc8 a) =
      let ca := gamma' interp S g a
      node (ca.bytes.take 8) (DY.Trunc.trunc8 a) (DY.Trunc.trunc8 ca.shape) [ca] := by
  unfold gamma'
  change ((({ input := a } : DY.Trunc.Trunc8.SubF DY.Bytes).pack).rec
    (concretizeAll interp S g)) = _
  rw [DY.Bytes.rec_eq concretizeTrunc (concretizeAll interp S g)]
  rfl

theorem gamma_trunc8 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (a : DY.Bytes) :
    gamma interp S g (DY.Trunc.trunc8 a) = (gamma interp S g a).take 8 := by
  unfold gamma; rw [gamma'_trunc8]; rfl

theorem gamma'_variant_pack (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (k : DY.Bytes) (v : Fin 4) (t : Fin 8) :
    gamma' interp S g (({ key := k, variation := v, torsion := t } :
        DY.X25519.Variant.SubF DY.Bytes).pack) =
      let ck := gamma' interp S g k
      node (variantBytes (torsionShift interp ck.bytes t) v)
        (({ key := k, variation := v, torsion := t } : DY.X25519.Variant.SubF DY.Bytes).pack)
        (({ key := ck.shape, variation := v, torsion := t } :
          DY.X25519.Variant.SubF DY.Bytes).pack) [ck] := by
  unfold gamma'
  rw [DY.Bytes.rec_eq (concretizeVariant interp) (concretizeAll interp S g)]
  rfl

theorem gamma'_trWireMsg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (v : UInt8) (rk : DY.Bytes) (c pc : UInt32) (ct pq : DY.Bytes)
    (ev : DY.TrWire.EncodingVariation) :
    gamma' interp S g (DY.TrWire.trWireMsg v rk c pc ct pq ev) =
      let crk := gamma' interp S g rk
      let cct := gamma' interp S g ct
      let cpq := gamma' interp S g pq
      let self := DY.TrWire.trWireMsg v rk c pc ct pq ev
      let ev' := { ev with fields := .extra 6 (.bytes (g.addr self)) 0 0 :: ev.fields }
      node (trWireBytes (g.addr self) ev
          { version := v.toNat, ratchetKey := crk.bytes, counter := c.toNat,
            previousCounter := pc.toNat, ciphertext := cct.bytes } cpq.bytes)
        self
        (DY.TrWire.trWireMsg v crk.shape c pc cct.shape cpq.shape ev')
        [crk, cct, cpq] := by
  unfold gamma'
  dsimp only [DY.TrWire.trWireMsg, DY.TrWire.CanTrWireMsg.trWireMsg,
    DY.TrWire.instCanTrWireMsgBytes]
  rw [DY.Bytes.rec_eq (concretizeTrWire g) (concretizeAll interp S g)]
  rfl

theorem gamma'_kemPk (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (sk : DY.Bytes) :
    gamma' interp S g (DY.PQKem.kemPk sk) =
      let s := gamma' interp S g sk
      opaqueNode (S.kemPk s.bytes) [s] := by
  unfold gamma'
  change ((({ sk := sk } : DY.PQKem.Pk.SubF DY.Bytes).pack).rec (concretizeAll interp S g)) = _
  rw [DY.Bytes.rec_eq (concretizeKemPk S) (concretizeAll interp S g)]
  rfl

theorem gamma'_kemEncap_fst_real {interp : ExternInterpretation} (S : OpaqueSymbolSemantics)
    (g : Ghost) (hReal : RealPrimsMatch interp) {maxExtra : Nat} {pk e : DY.Bytes}
    {ct ss : HwBytes}
    (hpk : (gamma interp S g pk).length = 1568)
    (he : (gamma interp S g e).length = 32)
    (hb : kyber1024EncapsBounded maxExtra (gamma interp S g pk) (gamma interp S g e) =
      some (ct, ss)) :
    gamma' interp S g (DY.PQKem.kemEncap pk e).1 =
      let cp := gamma' interp S g pk
      let ce := gamma' interp S g e
      node ct (DY.PQKem.kemEncap pk e).1 (DY.PQKem.kemEncap cp.shape ce.shape).1 [cp, ce] := by
  obtain ⟨henc, hct_len, _⟩ := interp_kyberEncaps_real_of_bounded hReal hpk he hb
  unfold gamma'
  change ((({ pk := pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack).rec
    (concretizeAll interp S g)) = _
  rw [DY.Bytes.rec_eq (concretizeKemEncap interp) (concretizeAll interp S g)]
  dsimp only [concretizeKemEncap]
  change (if (gamma interp S g e).length = 32 then _ else _) = _
  simp only [he, ↓reduceIte]
  change node (((interp kyberEncapsSymbol
    [gamma interp S g pk, gamma interp S g e]).getD []).take 1568) _ _ _ = _
  rw [henc, Option.getD_some, List.take_left' hct_len]
  rfl

theorem gamma'_kemEncap_snd_real {interp : ExternInterpretation} (S : OpaqueSymbolSemantics)
    (g : Ghost) (hReal : RealPrimsMatch interp) {maxExtra : Nat} {pk e : DY.Bytes}
    {ct ss : HwBytes}
    (hpk : (gamma interp S g pk).length = 1568)
    (he : (gamma interp S g e).length = 32)
    (hb : kyber1024EncapsBounded maxExtra (gamma interp S g pk) (gamma interp S g e) =
      some (ct, ss)) :
    gamma' interp S g (DY.PQKem.kemEncap pk e).2 =
      let cp := gamma' interp S g pk
      let ce := gamma' interp S g e
      node ss (DY.PQKem.kemEncap pk e).2 (DY.PQKem.kemEncap cp.shape ce.shape).2 [cp, ce] := by
  obtain ⟨henc, hct_len, _⟩ := interp_kyberEncaps_real_of_bounded hReal hpk he hb
  unfold gamma'
  change ((({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack).rec
    (concretizeAll interp S g)) = _
  rw [DY.Bytes.rec_eq (concretizeKemSS interp S) (concretizeAll interp S g)]
  dsimp only [concretizeKemSS]
  change (if (gamma interp S g e).length = 32 then _ else _) = _
  simp only [he, ↓reduceIte]
  change node (((interp kyberEncapsSymbol
    [gamma interp S g pk, gamma interp S g e]).getD []).drop 1568) _ _ _ = _
  rw [henc, Option.getD_some, List.drop_left' hct_len]
  rfl

theorem gamma'_kemRejKey (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (sk cipher : DY.Bytes) :
    gamma' interp S g (DY.PQKem.kemRejKey sk cipher) =
      let s := gamma' interp S g sk
      let c := gamma' interp S g cipher
      node (S.kemDecap s.bytes c.bytes)
        (DY.PQKem.kemRejKey sk cipher) (DY.PQKem.kemRejKey s.shape c.shape) [s, c] := by
  unfold gamma'
  change ((({ sk := sk, cipher := cipher } : DY.PQKem.RejKey.SubF DY.Bytes).pack).rec
    (concretizeAll interp S g)) = _
  rw [DY.Bytes.rec_eq (concretizeKemRej S) (concretizeAll interp S g)]
  rfl

theorem gamma'_vk (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (sk : DY.Bytes) :
    gamma' interp S g (DY.Signature.vk sk) =
      opaqueNode (S.vk (gamma interp S g sk)) [gamma' interp S g sk] := by
  unfold gamma'
  change ((({ sk := sk } : DY.Signature.Vk.SubF DY.Bytes).pack).rec
    (concretizeAll interp S g)) = _
  rw [DY.Bytes.rec_eq (concretizeVk S) (concretizeAll interp S g)]
  rfl

theorem gamma'_sign (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (sk n m : DY.Bytes) :
    gamma' interp S g (DY.Signature.sign sk n m) =
      opaqueNode (S.sign (gamma interp S g sk) (gamma interp S g n) (gamma interp S g m))
        [gamma' interp S g sk, gamma' interp S g n, gamma' interp S g m] := by
  unfold gamma'
  change ((({ sk := sk, nonce := n, msg := m } : DY.Signature.Sign.SubF DY.Bytes).pack).rec
    (concretizeAll interp S g)) = _
  rw [DY.Bytes.rec_eq (concretizeSign S) (concretizeAll interp S g)]
  rfl

end Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
