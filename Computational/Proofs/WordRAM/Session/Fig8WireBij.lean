/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQueryWire  -- proof-setup: allow-public-import WireBij appears in statements
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.TargetCodecs  -- proof-setup: allow-public-import target interfaces appear in statements
public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM  -- proof-setup: allow-public-import CkaG, PrngG, FsG, Fig8G and Fig8DFG appear in statements

/-!
# `WireBij` instances for the Figure 8 and `DeliverForge` Session target interfaces

**Not trusted.**

Proves the two-sided value round-trips for the `TargetCodecs` Figure 8 / FS-AEAD / CKA / PRF-PRNG
encodings (with no heavy proof imports) and constructs `OpQuery.WireBij` instances matching the
trusted `HeadlineRAM` game abbreviations:

* `ckaWireBij : WireBij (CkaG Pt) (ckaTargetIface ℓ Pt)`
* `prngWireBij : WireBij (PrngG Pt) (prngTargetIface ℓ Pt)`
* `fsaeadHeaderWireBij : WireBij (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)`
* `fig8SmWireBij : WireBij (Fig8G Pt ℓ) (fig8SmIface ℓ Pt)`
* `fig8SmDFWireBij : WireBij (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt)`

Also provides the one-line `fwdU` compatibility lemmas `*_fwdU` required by `LiftCompileSess` and
`LiftCompilePad`.
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.CryptoGames (Party)
open _root_.CryptoGames.HMAC (keyToBytes32)
open _root_.CryptoGames.HKDF (bytesToKey32)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState ReceiveResult)
open _root_.CryptoGames.Ratchet.LibsignalInst (Salt32 LibsignalCiphertextWithSalt32
  LibsignalMsgPublicPart)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoGames.SM (RecvResult)
open _root_.ReductionDsl (partyToBool boolToParty salt32V salt32OfV lpubT lpubV lpubOfV
  wireSaltCtV wireSaltCtOfV lctV lctOfV fsSendStV fsSendStOfV fsRecvStV fsRecvStOfV
  fsRrT fsRrEnc fsRrDec ckaStV ckaStOfV fig8CtV fig8CtOfV fig8StT fig8StV fig8StOfV
  smRrT smRrEnc smRrDec PlainT CKATag PRNGTag FSAEADTag SMTag SMTagDF
  ckaTargetIface prngTargetIface fsaeadHeaderIface fig8SmIface fig8SmIfaceDF)
open CryptoVerification.E2E.RAM (CkaG PrngG FsG Fig8G Fig8DFG)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)

namespace Computational.Proofs.WordRAM.Session.Fig8WireBij

/-! ## 1. Self-contained `TargetCodecs` value round-trips -/

section Roundtrips

private theorem extractLsb'_zero_bytesToKey32_cons (b : BitVec 8) (acc : BitVec 256) :
    ((acc <<< 8) ||| b.zeroExtend 256).extractLsb' 0 8 = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have h256 : i < 256 := by omega
  simp [hi, h256]

private theorem extractLsb'_succ_bytesToKey32_cons (b : BitVec 8) (acc : BitVec 256) (j : ℕ)
    (hj : j + 1 < 32) :
    ((acc <<< 8) ||| b.zeroExtend 256).extractLsb' (8 * (j + 1)) 8 =
      acc.extractLsb' (8 * j) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have h1 : ¬ (8 * (j + 1) + i < 8) := by omega
  have h2 : 8 * (j + 1) + i < 256 := by omega
  have h3 : 8 * (j + 1) + i - 8 = 8 * j + i := by omega
  have hb : b.getLsbD (8 * (j + 1) + i) = false := by
    unfold BitVec.getLsbD
    exact Nat.testBit_lt_two_pow
      (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [h1, h2, h3, hb]

private theorem extractLsb'_bytesToKey32 (bs : List (BitVec 8)) (j : ℕ)
    (hj : j < bs.length) (h32 : j < 32) :
    (bytesToKey32 bs).extractLsb' (8 * j) 8 = bs[j] := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons b rest ih =>
      cases j with
      | zero =>
          simpa [bytesToKey32] using extractLsb'_zero_bytesToKey32_cons b (bytesToKey32 rest)
      | succ j =>
          have hcons : bytesToKey32 (b :: rest) =
              (bytesToKey32 rest <<< 8) ||| b.zeroExtend 256 := rfl
          rw [hcons, extractLsb'_succ_bytesToKey32_cons b (bytesToKey32 rest) j h32,
            List.getElem_cons_succ]
          exact ih j (by simpa using hj) (by omega)

theorem bytesToKey32_keyToBytes32 (k : BitVec 256) :
    bytesToKey32 (keyToBytes32 k) = k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : i / 8 < 32 := by omega
  have hr : i % 8 < 8 := by omega
  have hbyte := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8))
    (extractLsb'_bytesToKey32 (keyToBytes32 k) (i / 8) (by simp [keyToBytes32, hj]) hj)
  simp only [keyToBytes32, List.getElem_ofFn, BitVec.getLsbD_extractLsb', hr, decide_true,
    Bool.true_and, Nat.div_add_mod] at hbyte
  exact hbyte

theorem keyToBytes32_bytesToKey32 (bs : List (BitVec 8)) (h : bs.length = 32) :
    keyToBytes32 (bytesToKey32 bs) = bs := by
  refine List.ext_getElem (by simp [keyToBytes32, h]) fun j h1 h2 => ?_
  simp only [keyToBytes32, List.getElem_ofFn]
  exact extractLsb'_bytesToKey32 bs j h2 (by omega)

theorem boolToParty_partyToBool (p : Party) : boolToParty (partyToBool p) = p := by
  cases p <;> rfl

theorem partyToBool_boolToParty (b : Bool) : partyToBool (boolToParty b) = b := by
  cases b <;> rfl

theorem salt32OfV_salt32V (s : Salt32) : salt32OfV (salt32V s) = s := by
  apply Subtype.ext
  change keyToBytes32 (bytesToKey32 s.toList) = s.toList
  exact keyToBytes32_bytesToKey32 s.toList s.toList_length

theorem salt32V_salt32OfV (x : BitVec 256) : salt32V (salt32OfV x) = x :=
  bytesToKey32_keyToBytes32 x

variable {ℓ : ℕ} {Pt : Type}

theorem lpubOfV_lpubV (p : LibsignalMsgPublicPart) :
    lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p) = p := by
  cases p
  simp [lpubV, lpubOfV, salt32OfV_salt32V]

theorem lpubV_lpubOfV (v : (lpubT (ℓ := ℓ) (Pt := Pt)).denote) :
    lpubV (ℓ := ℓ) (Pt := Pt) (lpubOfV v) = v := by
  rcases v with ⟨pn, pqmsg, sv, addrs⟩
  simp [lpubV, lpubOfV, salt32V_salt32OfV]

theorem wireSaltCtOfV_wireSaltCtV (c : LibsignalCiphertextWithSalt32) :
    wireSaltCtOfV (ℓ := ℓ) (Pt := Pt) (wireSaltCtV c) = c := by
  rcases c with ⟨w, s⟩
  simp [wireSaltCtV, wireSaltCtOfV, salt32OfV_salt32V]

theorem wireSaltCtV_wireSaltCtOfV (v : (_root_.ReductionDsl.wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) :
    wireSaltCtV (ℓ := ℓ) (Pt := Pt) (wireSaltCtOfV v) = v := by
  rcases v with ⟨w, sv⟩
  simp [wireSaltCtV, wireSaltCtOfV, salt32V_salt32OfV]

theorem lctOfV_lctV (c : ℕ × LibsignalCiphertextWithSalt32) :
    lctOfV (ℓ := ℓ) (Pt := Pt) (lctV c) = c := by
  rcases c with ⟨i, w⟩
  simp [lctV, lctOfV, wireSaltCtOfV_wireSaltCtV]

theorem lctV_lctOfV (v : (_root_.ReductionDsl.lctT (ℓ := ℓ) (Pt := Pt)).denote) :
    lctV (ℓ := ℓ) (Pt := Pt) (lctOfV v) = v := by
  rcases v with ⟨i, w⟩
  simp [lctV, lctOfV, wireSaltCtV_wireSaltCtOfV]

theorem fsSendStOfV_fsSendStV (s : RatchetSenderState (BitVec 256)) :
    fsSendStOfV (ℓ := ℓ) (Pt := Pt) (fsSendStV s) = s := by
  cases s; rfl

theorem fsSendStV_fsSendStOfV (v : (_root_.ReductionDsl.fsSendStT (ℓ := ℓ) (Pt := Pt)).denote) :
    fsSendStV (ℓ := ℓ) (Pt := Pt) (fsSendStOfV v) = v := by
  rcases v with ⟨ck, idx⟩; rfl

theorem fsRecvStOfV_fsRecvStV (r : RatchetReceiverState (BitVec 256) (BitVec 256)) :
    fsRecvStOfV (ℓ := ℓ) (Pt := Pt) (fsRecvStV r) = r := by
  cases r; rfl

theorem fsRecvStV_fsRecvStOfV (v : (_root_.ReductionDsl.fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) :
    fsRecvStV (ℓ := ℓ) (Pt := Pt) (fsRecvStOfV v) = v := by
  rcases v with ⟨ck, idx, sk⟩; rfl

theorem ckaStOfV_ckaStV (s : _root_.CryptoGames.CKA.DDH.State (BitVec 256) Pt) :
    ckaStOfV (ℓ := ℓ) (Pt := Pt) (ckaStV s) = s := by
  cases s <;> rfl

theorem ckaStV_ckaStOfV (v : (_root_.ReductionDsl.ckaStT (ℓ := ℓ) (Pt := Pt)).denote) :
    ckaStV (ℓ := ℓ) (Pt := Pt) (ckaStOfV v) = v := by
  rcases v with h | x <;> rfl

theorem fig8CtOfV_fig8CtV (c : Fig8C Pt) :
    fig8CtOfV (ℓ := ℓ) (Pt := Pt) (fig8CtV c) = c := by
  rcases c with ⟨h, lc⟩
  simp [fig8CtV, fig8CtOfV, lctOfV_lctV]

theorem fig8CtV_fig8CtOfV (v : (_root_.ReductionDsl.fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) :
    fig8CtV (ℓ := ℓ) (Pt := Pt) (fig8CtOfV v) = v := by
  rcases v with ⟨h, lc⟩
  simp [fig8CtV, fig8CtOfV, lctV_lctOfV]

theorem fig8StOfV_fig8StV (s : Fig8St Pt) :
    fig8StOfV (ℓ := ℓ) (Pt := Pt) (fig8StV s) = s := by
  rcases s with ⟨p, rk, vS, vR, γ, cur, tcur⟩
  simp only [fig8StV, fig8StOfV, boolToParty_partyToBool, Option.map_map, Function.comp_def,
    fsSendStOfV_fsSendStV, fsRecvStOfV_fsRecvStV, ckaStOfV_ckaStV]
  have hvS : Option.map (fun x => x) vS = vS := by cases vS <;> rfl
  have hvR : (fun k => Option.map (fun x => x) (vR k)) = vR := by
    funext k; cases vR k <;> rfl
  rw [hvS, hvR]

theorem fig8StV_fig8StOfV (v : (fig8StT (ℓ := ℓ) (Pt := Pt)).denote) :
    fig8StV (ℓ := ℓ) (Pt := Pt) (fig8StOfV v) = v := by
  rcases v with ⟨p, rk, vS, vR, γ, cur, tcur⟩
  simp only [fig8StV, fig8StOfV, partyToBool_boolToParty, Option.map_map, Function.comp_def,
    fsSendStV_fsSendStOfV, fsRecvStV_fsRecvStOfV, ckaStV_ckaStOfV]
  have hvS : Option.map (fun x => x) vS = vS := by cases vS <;> rfl
  have hvR : (fun k => Option.map (fun x => x) (vR k)) = vR := by
    funext k; cases vR k <;> rfl
  rw [hvS, hvR]

theorem fsRrDec_fsRrEnc {M : Type} {msgT : _root_.ReductionDsl.Ty (_root_.ReductionDsl.atomicSig ℓ Pt)}
    (encM : M → msgT.denote) (decM : msgT.denote → M) (h : ∀ x, decM (encM x) = x) :
    ∀ r : ReceiveResult M, fsRrDec (ℓ := ℓ) (Pt := Pt) decM (fsRrEnc encM r) = r
  | .rejected => rfl
  | .accepted i m => by
      simp only [fsRrEnc, fsRrDec, Option.map_map, Function.comp_def, h]
      cases m <;> rfl

theorem fsRrEnc_fsRrDec {M : Type} {msgT : _root_.ReductionDsl.Ty (_root_.ReductionDsl.atomicSig ℓ Pt)}
    (encM : M → msgT.denote) (decM : msgT.denote → M) (h : ∀ y, encM (decM y) = y) :
    ∀ v : (fsRrT (ℓ := ℓ) (Pt := Pt) msgT).denote,
      fsRrEnc (ℓ := ℓ) (Pt := Pt) encM (fsRrDec decM v) = v
  | .inl () => rfl
  | .inr (i, m) => by
      simp only [fsRrEnc, fsRrDec, Option.map_map, Function.comp_def, h]
      cases m <;> rfl

theorem smRrDec_smRrEnc {M : Type} {msgT : _root_.ReductionDsl.Ty (_root_.ReductionDsl.atomicSig ℓ Pt)}
    (encM : M → msgT.denote) (decM : msgT.denote → M) (h : ∀ x, decM (encM x) = x) :
    ∀ r : RecvResult M, smRrDec (ℓ := ℓ) (Pt := Pt) decM (smRrEnc encM r) = r
  | .rejected => rfl
  | .accepted t i m => by
      simp only [smRrEnc, smRrDec, Option.map_map, Function.comp_def, h]
      cases m <;> rfl

theorem smRrEnc_smRrDec {M : Type} {msgT : _root_.ReductionDsl.Ty (_root_.ReductionDsl.atomicSig ℓ Pt)}
    (encM : M → msgT.denote) (decM : msgT.denote → M) (h : ∀ y, encM (decM y) = y) :
    ∀ v : (smRrT (ℓ := ℓ) (Pt := Pt) msgT).denote,
      smRrEnc (ℓ := ℓ) (Pt := Pt) encM (smRrDec decM v) = v
  | .inl () => rfl
  | .inr (t, i, m) => by
      simp only [smRrEnc, smRrDec, Option.map_map, Function.comp_def, h]
      cases m <;> rfl

theorem fsRr_lpub_back_fwd
    (v : (fsRrT (ℓ := ℓ) (Pt := Pt)
      (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))).denote) :
    fsRrEnc (ℓ := ℓ) (Pt := Pt) (fun (p, m) => (lpubV p, m))
      (fsRrDec (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))
        (fun (pv, m) => (lpubOfV pv, m)) v) = v :=
  fsRrEnc_fsRrDec
    (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))
    (fun (p, m) => (lpubV p, m)) (fun (pv, m) => (lpubOfV pv, m))
    (fun ⟨pv, m⟩ => by simp [lpubV_lpubOfV]) v

theorem fsRr_lpub_fwd_back (r : ReceiveResult (LibsignalMsgPublicPart × Plain ℓ)) :
    fsRrDec (ℓ := ℓ) (Pt := Pt)
      (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))
      (fun (pv, m) => (lpubOfV pv, m))
      (fsRrEnc (fun (p, m) => (lpubV p, m)) r) = r :=
  fsRrDec_fsRrEnc
    (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))
    (fun (p, m) => (lpubV p, m)) (fun (pv, m) => (lpubOfV pv, m))
    (fun ⟨p, m⟩ => by simp [lpubOfV_lpubV]) r

theorem smRr_lpub_back_fwd
    (v : (smRrT (ℓ := ℓ) (Pt := Pt)
      (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))).denote) :
    smRrEnc (ℓ := ℓ) (Pt := Pt) (fun (pub, m) => (lpubV pub, m))
      (smRrDec (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))
        (fun (pv, m) => (lpubOfV pv, m)) v) = v :=
  smRrEnc_smRrDec
    (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))
    (fun (pub, m) => (lpubV pub, m)) (fun (pv, m) => (lpubOfV pv, m))
    (fun ⟨pv, m⟩ => by simp [lpubV_lpubOfV]) v

theorem smRr_lpub_fwd_back (r : RecvResult (LibsignalMsgPublicPart × Plain ℓ)) :
    smRrDec (ℓ := ℓ) (Pt := Pt)
      (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))
      (fun (pv, m) => (lpubOfV pv, m))
      (smRrEnc (fun (pub, m) => (lpubV pub, m)) r) = r :=
  smRrDec_smRrEnc
    (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))
    (fun (pub, m) => (lpubV pub, m)) (fun (pv, m) => (lpubOfV pv, m))
    (fun ⟨pub, m⟩ => by simp [lpubOfV_lpubV]) r

end Roundtrips

/-! ## 2. `WireBij` instances for the 5 Figure 8 / `DeliverForge` target interfaces -/

section Bijections

variable (ℓ : ℕ) (Pt : Type) [SampleableType Pt]

/-! ### 2.1 `ckaTargetIface` (`CkaG Pt`) -/

@[expose] def ckaToQ : (g : CKATag) → ((ckaTargetIface ℓ Pt).dom g).denote → (CkaG Pt).Domain
  | .send, p => .inl (.inl (.inl (.inl (boolToParty p))))
  | .sendBad, (p, r) => .inl (.inl (.inl (.inr (boolToParty p, r))))
  | .chall, p => .inl (.inl (.inr (boolToParty p)))
  | .receive, p => .inl (.inr (boolToParty p))
  | .corr, p => .inr (boolToParty p)

@[expose] def ckaOfQ : (CkaG Pt).Domain → Σ g : CKATag, ((ckaTargetIface ℓ Pt).dom g).denote
  | .inl (.inl (.inl (.inl p))) => ⟨.send, partyToBool p⟩
  | .inl (.inl (.inl (.inr (p, r)))) => ⟨.sendBad, (partyToBool p, r)⟩
  | .inl (.inl (.inr p)) => ⟨.chall, partyToBool p⟩
  | .inl (.inr p) => ⟨.receive, partyToBool p⟩
  | .inr p => ⟨.corr, partyToBool p⟩

@[expose] def ckaAnsBack : (g : CKATag) → (x : ((ckaTargetIface ℓ Pt).dom g).denote) →
    (CkaG Pt).Range (ckaToQ ℓ Pt g x) → ((ckaTargetIface ℓ Pt).cod g).denote
  | .send, _, r => r
  | .sendBad, _, r => r
  | .chall, _, r => r
  | .receive, _, r => r
  | .corr, _, r => r.map ckaStV

@[expose] def ckaAnsFwd : (g : CKATag) → (x : ((ckaTargetIface ℓ Pt).dom g).denote) →
    ((ckaTargetIface ℓ Pt).cod g).denote → (CkaG Pt).Range (ckaToQ ℓ Pt g x)
  | .send, _, r => r
  | .sendBad, _, r => r
  | .chall, _, r => r
  | .receive, _, r => r
  | .corr, _, r => r.map ckaStOfV

/-- **`WireBij` for `ckaTargetIface` (`CkaG Pt`).** -/
@[expose] def ckaWireBij : WireBij (CkaG Pt) (ckaTargetIface ℓ Pt) where
  toQ := ckaToQ ℓ Pt
  enc_eq := by intro g x; cases g <;> rfl
  ofQ := ckaOfQ ℓ Pt
  ofQ_toQ := by
    intro g x
    cases g <;> simp [ckaToQ, ckaOfQ, partyToBool_boolToParty]
  toQ_ofQ := by
    rintro ((((p | ⟨p, r⟩) | p) | p) | p) <;> simp [ckaToQ, ckaOfQ, boolToParty_partyToBool]
  ansBack := ckaAnsBack ℓ Pt
  dec_heq := by intro g x; cases g <;> exact HEq.rfl
  ansFwd := ckaAnsFwd ℓ Pt
  back_fwd
    | .send, _, _ | .sendBad, _, _ | .chall, _, _ | .receive, _, _ => rfl
    | .corr, _, none => rfl
    | .corr, _, some v => congrArg some (ckaStV_ckaStOfV v)
  fwd_back
    | .send, _, _ | .sendBad, _, _ | .chall, _, _ | .receive, _, _ => rfl
    | .corr, _, none => rfl
    | .corr, _, some s => congrArg some (ckaStOfV_ckaStV s)

theorem ckaTarget_fwdU (u : ℕ) : (ckaTargetIface ℓ Pt).fwdU u =
    (liftM ((unifSpec + CkaG Pt).query (.inl u)) :
      OracleComp (unifSpec + CkaG Pt) (unifSpec.Range u)) := rfl

/-! ### 2.2 `prngTargetIface` (`PrngG Pt`) -/

@[expose] def prngToQ : (g : PRNGTag) → ((prngTargetIface ℓ Pt).dom g).denote → (PrngG Pt).Domain
  | .process, i => .inl (.inl (.inl i))
  | .challPrng, i => .inl (.inl (.inr i))
  | .challPrf, i => .inl (.inr i)
  | .corr, () => .inr ()

@[expose] def prngOfQ : (PrngG Pt).Domain → Σ g : PRNGTag, ((prngTargetIface ℓ Pt).dom g).denote
  | .inl (.inl (.inl i)) => ⟨.process, i⟩
  | .inl (.inl (.inr i)) => ⟨.challPrng, i⟩
  | .inl (.inr i) => ⟨.challPrf, i⟩
  | .inr () => ⟨.corr, ()⟩

@[expose] def prngAnsBack : (g : PRNGTag) → (x : ((prngTargetIface ℓ Pt).dom g).denote) →
    (PrngG Pt).Range (prngToQ ℓ Pt g x) → ((prngTargetIface ℓ Pt).cod g).denote
  | .process, _, r => r
  | .challPrng, _, r => r
  | .challPrf, _, r => r
  | .corr, _, r => r

@[expose] def prngAnsFwd : (g : PRNGTag) → (x : ((prngTargetIface ℓ Pt).dom g).denote) →
    ((prngTargetIface ℓ Pt).cod g).denote → (PrngG Pt).Range (prngToQ ℓ Pt g x)
  | .process, _, r => r
  | .challPrng, _, r => r
  | .challPrf, _, r => r
  | .corr, _, r => r

/-- **`WireBij` for `prngTargetIface` (`PrngG Pt`).** -/
@[expose] def prngWireBij : WireBij (PrngG Pt) (prngTargetIface ℓ Pt) where
  toQ := prngToQ ℓ Pt
  enc_eq := by intro g x; cases g <;> rfl
  ofQ := prngOfQ ℓ Pt
  ofQ_toQ := by intro g x; cases g <;> rfl
  toQ_ofQ := by rintro (((i | i) | i) | ⟨⟩) <;> rfl
  ansBack := prngAnsBack ℓ Pt
  dec_heq := by intro g x; cases g <;> exact HEq.rfl
  ansFwd := prngAnsFwd ℓ Pt
  back_fwd := by intro g x b; cases g <;> rfl
  fwd_back := by intro g x a; cases g <;> rfl

theorem prngTarget_fwdU (u : ℕ) : (prngTargetIface ℓ Pt).fwdU u =
    (liftM ((unifSpec + PrngG Pt).query (.inl u)) :
      OracleComp (unifSpec + PrngG Pt) (unifSpec.Range u)) := rfl

/-! ### 2.3 `fsaeadHeaderIface` (`FsG Pt ℓ`) -/

@[expose] def fsHdrToQ : (g : FSAEADTag) → ((fsaeadHeaderIface ℓ Pt).dom g).denote →
    (FsG Pt ℓ).Domain
  | .tr, (h, (pv, m)) => .inl (.inl (.inl (.inl (.inl (h, (lpubOfV pv, m))))))
  | .ch, (h, ((pv0, m0), (pv1, m1))) =>
      .inl (.inl (.inl (.inl (.inr (h, ((lpubOfV pv0, m0), (lpubOfV pv1, m1)))))))
  | .cs, () => .inl (.inl (.inl (.inr ())))
  | .cr, () => .inl (.inl (.inr ()))
  | .dl, (h, cv) => .inl (.inr (h, lctOfV cv))
  | .ij, (h, cv) => .inr (h, lctOfV cv)

@[expose] def fsHdrOfQ : (FsG Pt ℓ).Domain →
    Σ g : FSAEADTag, ((fsaeadHeaderIface ℓ Pt).dom g).denote
  | .inl (.inl (.inl (.inl (.inl (h, (p, m)))))) => ⟨.tr, (h, (lpubV p, m))⟩
  | .inl (.inl (.inl (.inl (.inr (h, ((p0, m0), (p1, m1))))))) =>
      ⟨.ch, (h, ((lpubV p0, m0), (lpubV p1, m1)))⟩
  | .inl (.inl (.inl (.inr ()))) => ⟨.cs, ()⟩
  | .inl (.inl (.inr ())) => ⟨.cr, ()⟩
  | .inl (.inr (h, c)) => ⟨.dl, (h, lctV c)⟩
  | .inr (h, c) => ⟨.ij, (h, lctV c)⟩

@[expose] def fsHdrAnsBack : (g : FSAEADTag) → (x : ((fsaeadHeaderIface ℓ Pt).dom g).denote) →
    (FsG Pt ℓ).Range (fsHdrToQ ℓ Pt g x) → ((fsaeadHeaderIface ℓ Pt).cod g).denote
  | .tr, _, r => r.map lctV
  | .ch, _, r => r.map lctV
  | .cs, _, r => r.map fsSendStV
  | .cr, _, r => r.map fun (ss, rs) => (fsSendStV ss, fsRecvStV rs)
  | .dl, _, r => r.map (fsRrEnc fun (p, m) => (lpubV p, m))
  | .ij, _, r => r.map (fsRrEnc fun (p, m) => (lpubV p, m))

@[expose] def fsHdrAnsFwd : (g : FSAEADTag) → (x : ((fsaeadHeaderIface ℓ Pt).dom g).denote) →
    ((fsaeadHeaderIface ℓ Pt).cod g).denote → (FsG Pt ℓ).Range (fsHdrToQ ℓ Pt g x)
  | .tr, _, r => r.map lctOfV
  | .ch, _, r => r.map lctOfV
  | .cs, _, r => r.map fsSendStOfV
  | .cr, _, r => r.map fun (ss, rs) => (fsSendStOfV ss, fsRecvStOfV rs)
  | .dl, _, r => r.map (fsRrDec (msgT := .prod lpubT PlainT) fun (pv, m) => (lpubOfV pv, m))
  | .ij, _, r => r.map (fsRrDec (msgT := .prod lpubT PlainT) fun (pv, m) => (lpubOfV pv, m))

/-- **`WireBij` for `fsaeadHeaderIface` (`FsG Pt ℓ`).** -/
@[expose] def fsaeadHeaderWireBij : WireBij (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt) where
  toQ := fsHdrToQ ℓ Pt
  enc_eq := by intro g x; cases g <;> rfl
  ofQ := fsHdrOfQ ℓ Pt
  ofQ_toQ := by
    intro g x
    cases g <;> simp [fsHdrToQ, fsHdrOfQ, lpubV_lpubOfV, lctV_lctOfV]
  toQ_ofQ := by
    rintro ((((((⟨h, p, m⟩ | ⟨h, ⟨p0, m0⟩, ⟨p1, m1⟩⟩) | ⟨⟩) | ⟨⟩) | ⟨h, c⟩) | ⟨h, c⟩)) <;>
      simp [fsHdrToQ, fsHdrOfQ, lpubOfV_lpubV, lctOfV_lctV]
  ansBack := fsHdrAnsBack ℓ Pt
  dec_heq := by intro g x; cases g <;> exact HEq.rfl
  ansFwd := fsHdrAnsFwd ℓ Pt
  back_fwd
    | .tr, _, none | .ch, _, none | .cs, _, none | .cr, _, none | .dl, _, none | .ij, _, none => rfl
    | .tr, _, some v | .ch, _, some v => congrArg some (lctV_lctOfV v)
    | .cs, _, some v => congrArg some (fsSendStV_fsSendStOfV v)
    | .cr, _, some (ss, rs) =>
        congrArg some (Prod.ext (fsSendStV_fsSendStOfV ss) (fsRecvStV_fsRecvStOfV rs))
    | .dl, _, some v | .ij, _, some v => congrArg some (fsRr_lpub_back_fwd v)
  fwd_back
    | .tr, _, none | .ch, _, none | .cs, _, none | .cr, _, none | .dl, _, none | .ij, _, none => rfl
    | .tr, _, some c | .ch, _, some c => congrArg some (lctOfV_lctV c)
    | .cs, _, some s => congrArg some (fsSendStOfV_fsSendStV s)
    | .cr, _, some (ss, rs) =>
        congrArg some (Prod.ext (fsSendStOfV_fsSendStV (ℓ := ℓ) (Pt := Pt) ss)
          (fsRecvStOfV_fsRecvStV (ℓ := ℓ) (Pt := Pt) rs))
    | .dl, _, some r | .ij, _, some r => congrArg some (fsRr_lpub_fwd_back r)

theorem fsaeadHeader_fwdU (u : ℕ) : (fsaeadHeaderIface ℓ Pt).fwdU u =
    (liftM ((unifSpec + FsG Pt ℓ).query (.inl u)) :
      OracleComp (unifSpec + FsG Pt ℓ) (unifSpec.Range u)) := rfl

/-! ### 2.4 `fig8SmIface` (`Fig8G Pt ℓ`) -/

@[expose] def fig8ToQ : (g : SMTag) → ((fig8SmIface ℓ Pt).dom g).denote → (Fig8G Pt ℓ).Domain
  | .tr, (p, ((pv, m), r)) => .inl (.inl (.inl (.inl (boolToParty p, (lpubOfV pv, m), r))))
  | .ch, (p, ((pv0, m0), ((pv1, m1), r))) =>
      .inl (.inl (.inl (.inr (boolToParty p, (lpubOfV pv0, m0), (lpubOfV pv1, m1), r))))
  | .dl, (p, cv) => .inl (.inl (.inr (boolToParty p, fig8CtOfV cv)))
  | .ij, (p, cv) => .inl (.inr (boolToParty p, fig8CtOfV cv))
  | .cr, p => .inr (boolToParty p)

@[expose] def fig8OfQ : (Fig8G Pt ℓ).Domain → Σ g : SMTag, ((fig8SmIface ℓ Pt).dom g).denote
  | .inl (.inl (.inl (.inl (p, (pub, m), r)))) => ⟨.tr, (partyToBool p, ((lpubV pub, m), r))⟩
  | .inl (.inl (.inl (.inr (p, (pub0, m0), (pub1, m1), r)))) =>
      ⟨.ch, (partyToBool p, ((lpubV pub0, m0), ((lpubV pub1, m1), r)))⟩
  | .inl (.inl (.inr (p, c))) => ⟨.dl, (partyToBool p, fig8CtV c)⟩
  | .inl (.inr (p, c)) => ⟨.ij, (partyToBool p, fig8CtV c)⟩
  | .inr p => ⟨.cr, partyToBool p⟩

@[expose] def fig8AnsBack : (g : SMTag) → (x : ((fig8SmIface ℓ Pt).dom g).denote) →
    (Fig8G Pt ℓ).Range (fig8ToQ ℓ Pt g x) → ((fig8SmIface ℓ Pt).cod g).denote
  | .tr, _, r => r.map fig8CtV
  | .ch, _, r => r.map fig8CtV
  | .dl, _, r => r.map (smRrEnc fun (pub, m) => (lpubV pub, m))
  | .ij, _, r => r.map (smRrEnc fun (pub, m) => (lpubV pub, m))
  | .cr, _, r => r.map fig8StV

@[expose] def fig8AnsFwd : (g : SMTag) → (x : ((fig8SmIface ℓ Pt).dom g).denote) →
    ((fig8SmIface ℓ Pt).cod g).denote → (Fig8G Pt ℓ).Range (fig8ToQ ℓ Pt g x)
  | .tr, _, r => r.map fig8CtOfV
  | .ch, _, r => r.map fig8CtOfV
  | .dl, _, r => r.map (smRrDec (msgT := .prod lpubT PlainT) fun (pv, m) => (lpubOfV pv, m))
  | .ij, _, r => r.map (smRrDec (msgT := .prod lpubT PlainT) fun (pv, m) => (lpubOfV pv, m))
  | .cr, _, r => r.map fig8StOfV

/-- **`WireBij` for `fig8SmIface` (`Fig8G Pt ℓ`).** -/
@[expose] def fig8SmWireBij : WireBij (Fig8G Pt ℓ) (fig8SmIface ℓ Pt) where
  toQ := fig8ToQ ℓ Pt
  enc_eq := by intro g x; cases g <;> rfl
  ofQ := fig8OfQ ℓ Pt
  ofQ_toQ := by
    intro g x
    cases g <;> simp [fig8ToQ, fig8OfQ, partyToBool_boolToParty, lpubV_lpubOfV, fig8CtV_fig8CtOfV]
  toQ_ofQ := by
    rintro ((((⟨p, ⟨pub, m⟩, r⟩ | ⟨p, ⟨pub0, m0⟩, ⟨pub1, m1⟩, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p) <;>
      simp [fig8ToQ, fig8OfQ, boolToParty_partyToBool, lpubOfV_lpubV, fig8CtOfV_fig8CtV]
  ansBack := fig8AnsBack ℓ Pt
  dec_heq := by intro g x; cases g <;> exact HEq.rfl
  ansFwd := fig8AnsFwd ℓ Pt
  back_fwd
    | .tr, _, none | .ch, _, none | .dl, _, none | .ij, _, none | .cr, _, none => rfl
    | .tr, _, some v | .ch, _, some v => congrArg some (fig8CtV_fig8CtOfV v)
    | .dl, _, some v | .ij, _, some v => congrArg some (smRr_lpub_back_fwd v)
    | .cr, _, some v => congrArg some (fig8StV_fig8StOfV v)
  fwd_back
    | .tr, _, none | .ch, _, none | .dl, _, none | .ij, _, none | .cr, _, none => rfl
    | .tr, _, some c | .ch, _, some c => congrArg some (fig8CtOfV_fig8CtV c)
    | .dl, _, some r | .ij, _, some r => congrArg some (smRr_lpub_fwd_back r)
    | .cr, _, some s => congrArg some (fig8StOfV_fig8StV s)

theorem fig8Sm_fwdU (u : ℕ) : (fig8SmIface ℓ Pt).fwdU u =
    (liftM ((unifSpec + Fig8G Pt ℓ).query (.inl u)) :
      OracleComp (unifSpec + Fig8G Pt ℓ) (unifSpec.Range u)) := rfl

/-! ### 2.5 `fig8SmIfaceDF` (`Fig8DFG Pt ℓ`) -/

@[expose] def fig8DFToQ : (g : SMTagDF) → ((fig8SmIfaceDF ℓ Pt).dom g).denote →
    (Fig8DFG Pt ℓ).Domain
  | .tr, (p, ((pv, m), r)) => .inl (.inl (.inl (.inl (.inl (boolToParty p, (lpubOfV pv, m), r)))))
  | .ch, (p, ((pv0, m0), ((pv1, m1), r))) =>
      .inl (.inl (.inl (.inl (.inr (boolToParty p, (lpubOfV pv0, m0), (lpubOfV pv1, m1), r)))))
  | .dl, (p, cv) => .inl (.inl (.inl (.inr (boolToParty p, fig8CtOfV cv))))
  | .ij, (p, cv) => .inl (.inl (.inr (boolToParty p, fig8CtOfV cv)))
  | .cr, p => .inl (.inr (boolToParty p))
  | .df, (p, (cv1, cv2)) => .inr (boolToParty p, fig8CtOfV cv1, fig8CtOfV cv2)

@[expose] def fig8DFOfQ : (Fig8DFG Pt ℓ).Domain →
    Σ g : SMTagDF, ((fig8SmIfaceDF ℓ Pt).dom g).denote
  | .inl (.inl (.inl (.inl (.inl (p, (pub, m), r))))) =>
      ⟨.tr, (partyToBool p, ((lpubV pub, m), r))⟩
  | .inl (.inl (.inl (.inl (.inr (p, (pub0, m0), (pub1, m1), r))))) =>
      ⟨.ch, (partyToBool p, ((lpubV pub0, m0), ((lpubV pub1, m1), r)))⟩
  | .inl (.inl (.inl (.inr (p, c)))) => ⟨.dl, (partyToBool p, fig8CtV c)⟩
  | .inl (.inl (.inr (p, c))) => ⟨.ij, (partyToBool p, fig8CtV c)⟩
  | .inl (.inr p) => ⟨.cr, partyToBool p⟩
  | .inr (p, c1, c2) => ⟨.df, (partyToBool p, (fig8CtV c1, fig8CtV c2))⟩

@[expose] def fig8DFAnsBack : (g : SMTagDF) → (x : ((fig8SmIfaceDF ℓ Pt).dom g).denote) →
    (Fig8DFG Pt ℓ).Range (fig8DFToQ ℓ Pt g x) → ((fig8SmIfaceDF ℓ Pt).cod g).denote
  | .tr, _, r => r.map fig8CtV
  | .ch, _, r => r.map fig8CtV
  | .dl, _, r => r.map (smRrEnc fun (pub, m) => (lpubV pub, m))
  | .ij, _, r => r.map (smRrEnc fun (pub, m) => (lpubV pub, m))
  | .cr, _, r => r.map fig8StV
  | .df, _, r => r.map (smRrEnc fun (pub, m) => (lpubV pub, m))

@[expose] def fig8DFAnsFwd : (g : SMTagDF) → (x : ((fig8SmIfaceDF ℓ Pt).dom g).denote) →
    ((fig8SmIfaceDF ℓ Pt).cod g).denote → (Fig8DFG Pt ℓ).Range (fig8DFToQ ℓ Pt g x)
  | .tr, _, r => r.map fig8CtOfV
  | .ch, _, r => r.map fig8CtOfV
  | .dl, _, r => r.map (smRrDec (msgT := .prod lpubT PlainT) fun (pv, m) => (lpubOfV pv, m))
  | .ij, _, r => r.map (smRrDec (msgT := .prod lpubT PlainT) fun (pv, m) => (lpubOfV pv, m))
  | .cr, _, r => r.map fig8StOfV
  | .df, _, r => r.map (smRrDec (msgT := .prod lpubT PlainT) fun (pv, m) => (lpubOfV pv, m))

/-- **`WireBij` for `fig8SmIfaceDF` (`Fig8DFG Pt ℓ`).** -/
@[expose] def fig8SmDFWireBij : WireBij (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt) where
  toQ := fig8DFToQ ℓ Pt
  enc_eq := by intro g x; cases g <;> rfl
  ofQ := fig8DFOfQ ℓ Pt
  ofQ_toQ := by
    intro g x
    cases g <;>
      simp [fig8DFToQ, fig8DFOfQ, partyToBool_boolToParty, lpubV_lpubOfV, fig8CtV_fig8CtOfV]
  toQ_ofQ := by
    rintro (((((⟨p, ⟨pub, m⟩, r⟩ | ⟨p, ⟨pub0, m0⟩, ⟨pub1, m1⟩, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p) |
        ⟨p, c1, c2⟩) <;>
      simp [fig8DFToQ, fig8DFOfQ, boolToParty_partyToBool, lpubOfV_lpubV, fig8CtOfV_fig8CtV]
  ansBack := fig8DFAnsBack ℓ Pt
  dec_heq := by intro g x; cases g <;> exact HEq.rfl
  ansFwd := fig8DFAnsFwd ℓ Pt
  back_fwd
    | .tr, _, none | .ch, _, none | .dl, _, none | .ij, _, none | .cr, _, none | .df, _, none => rfl
    | .tr, _, some v | .ch, _, some v => congrArg some (fig8CtV_fig8CtOfV v)
    | .dl, _, some v | .ij, _, some v | .df, _, some v => congrArg some (smRr_lpub_back_fwd v)
    | .cr, _, some v => congrArg some (fig8StV_fig8StOfV v)
  fwd_back
    | .tr, _, none | .ch, _, none | .dl, _, none | .ij, _, none | .cr, _, none | .df, _, none => rfl
    | .tr, _, some c | .ch, _, some c => congrArg some (fig8CtOfV_fig8CtV c)
    | .dl, _, some r | .ij, _, some r | .df, _, some r => congrArg some (smRr_lpub_fwd_back r)
    | .cr, _, some s => congrArg some (fig8StOfV_fig8StV s)

theorem fig8SmDF_fwdU (u : ℕ) : (fig8SmIfaceDF ℓ Pt).fwdU u =
    (liftM ((unifSpec + Fig8DFG Pt ℓ).query (.inl u)) :
      OracleComp (unifSpec + Fig8DFG Pt ℓ) (unifSpec.Range u)) := rfl

end Bijections

end Computational.Proofs.WordRAM.Session.Fig8WireBij
