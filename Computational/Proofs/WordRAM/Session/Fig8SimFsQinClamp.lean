/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import compileFsAtomic, fig8RedsInst, fsPureAuxBundle, and ckaToFig8Adapters appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK  -- proof-setup: allow-public-import adaptQVal appears in exported query-payload unpacker
public import Computational.Proofs.WordRAM.Session.Fig8SimAssembler  -- proof-setup: allow-public-import fig8QinOf appears in exported query-fit bridges
public import Computational.Proofs.WordRAM.Session.Fig8SimFsMacroA  -- proof-setup: allow-public-import fsMCap, fsWLen, optPtBitsLe, optBytesLen, and Fig8SimPkg appear in exported signatures
public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in exported clamp peelers
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Session.Fig8LiftReSOK
import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst

/-!
# FS Privacy `fig8QinOf` Payload Unpacker, `compileFsAtomic` Guard, & Clamp Peelers
(`Session/Fig8SimFsQinClamp`, HLAY / SC3)

**Not trusted.** Part of the modular `#48` (`redFSPriv`) / `#49` (`redFSPrivCoin`) simulation suite:
- **§1 (`fig8QinOf` unpacker):** unpacks `fig8QinOf Pt ℓ w n t` (`LinkSlices.fig8QueryFit ℓ n t`)
  into `ValFitsW` on `(fig8SmCodec ℓ Pt).qenc t` (`fig8QinOf_valFitsW`) and into the exact 5-arm
  `adaptQVal ((fig8SmCodec ℓ Pt).qenc t)` payload invariant expected by `implEC_sessOK`
  (`adaptQVal_fsQin_bounds`: `.tr`/`.ch` message parts `≤ fsMCap ℓ`; `.dl`/`.ij` header key
  `optPtBitsLe 512` and wire ciphertext length `≤ fsWLen ℓ n`).
- **§2 (`compileFsAtomic` `guardRed` peeler):** lifts a `Fig8SimPkg` on the `ℓ < 10 ^ 6`
  `compilePureAuxRed` branch across `compileFsAtomic B0 R` via `Fig8SimPkg.guardRed` +
  `dummyRed_inlNone_fig8SimPkg`.
- **§3 (Total `v1SessionRedsHaltedClamped` peelers):** `fig8SimPkg_clamped_redFSPriv` (`#48`) and
  `fig8SimPkg_clamped_redFSPrivCoin` (`#49`) for arbitrary `qep : ℕ`, discharging `q + 4 < qep`
  out-of-range indices via `Fig8SimPkg.ite` + `dummyFig8SmRed_fig8SimPkg`.

LEAVES: none (supporting module for `#48 SESS-FIG8-9` & `#49 SESS-FIG8-10`).
-/

public section

set_option autoImplicit false

open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.PRFPRNG (fsaeadHeaderAdIface prngSMCodec)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq
  v1SessionRedsHaltedRaw_eq)
open CryptoVerification.E2E.RAM (Fig8G FsG sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow)
open OracleComp OracleSpec
open ReductionDsl (CostedReduction atomicFig8Ops fig8CtV fig8SmCodec fsaeadHeaderIface lpubV
  wireSaltCtV lctV)

namespace Computational.Proofs.WordRAM.Session.Fig8SimFsQinClamp

open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaToFig8Adapters compileFsAtomic
  fig8RedsInst fsPureAuxBundle)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds clampSessionCostedReductionFamily
  clampSessionCostedReductions dummyFig8CostedReds dummyFig8SmRed)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bv8_list_len
  encode_option_none_len encode_option_some_len encode_plain_len)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK (adaptQVal)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (optPtBitsLe)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (dummyFig8SmRed_fig8SimPkg
  dummyRed_inlNone_fig8SimPkg)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8_hQMaxFit)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf fig8QinOf_hQin)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8SimPkg
  fig8_valFitsW_qenc_of_natFieldsFit_and_fits)
open Computational.Proofs.WordRAM.Session.Fig8SimFsMacroA (fsMCap fsWLen)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8QueryFit sessQueryMaxF8 sessSendMaxF8)

/-! ## §1. `fig8QinOf` `ValFitsW` & `adaptQVal` Payload Unpacker -/

section QinUnpack

/-- `fig8QinOf Pt ℓ w n` implies `ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q` on encoded
queries. -/
theorem fig8QinOf_valFitsW {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    ∀ t, fig8QinOf Pt ℓ w n t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t) := by
  intro t ht
  obtain ⟨hnf, hlen⟩ := fig8QinOf_hQin t ht
  have hfitQ : Fits w (sessQueryMaxF8 ℓ n) := fig8_hQMaxFit hWin hℓ hW
  exact fig8_valFitsW_qenc_of_natFieldsFit_and_fits t hnf (lt_of_le_of_lt hlen hfitQ)

/-- Unpacks `fig8QinOf Pt ℓ w n t` into the exact 5-arm `adaptQVal ((fig8SmCodec ℓ Pt).qenc t)`
payload bounds expected by `implEC_sessOK`:
- `.tr` / `.ch`: honest message `(pq, addr)` byte lengths `≤ fsMCap ℓ` (`n`-independent);
- `.dl` / `.ij`: `optPtBitsLe 512` on header `Option Pt` and wire ciphertext length
  `≤ fsWLen ℓ n`. -/
theorem adaptQVal_fsQin_bounds {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (t : (Fig8G Pt ℓ).Domain) (ht : fig8QinOf Pt ℓ w n t) :
    match adaptQVal ((fig8SmCodec ℓ Pt).qenc t) with
    | .inl (.inl (.inl (.inl x))) =>
        (x.2.1.1.2.1.length ≤ fsMCap ℓ ∧ optBytesLen x.2.1.1.2.2.2 ≤ fsMCap ℓ) ∧ True
    | .inl (.inl (.inl (.inr x))) =>
        (x.2.1.1.2.1.length ≤ fsMCap ℓ ∧ optBytesLen x.2.1.1.2.2.2 ≤ fsMCap ℓ) ∧
        (x.2.2.1.1.2.1.length ≤ fsMCap ℓ ∧ optBytesLen x.2.2.1.1.2.2.2 ≤ fsMCap ℓ) ∧ True
    | .inl (.inl (.inr x)) => optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ fsWLen ℓ n
    | .inl (.inr x) => optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ fsWLen ℓ n
    | .inr _ => True := by
  have hfit := ht.2
  have hptOpt : ∀ o : Option Pt, optPtBitsLe 512 o := by
    intro o; cases o with | none => trivial | some p => exact hPt p
  rcases t with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, hdr, ct⟩) | ⟨p, hdr, ct⟩) | p
  · -- `.tr`
    dsimp only [fig8QueryFit] at hfit
    rcases m with ⟨⟨pn, pq, salt, ad?⟩, pl⟩
    have henc : 9 * (pq.length + optBytesLen ad?) + 8 * ℓ ≤
        (BitCodec.encode (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (p, ((⟨pn, pq, salt, ad?⟩, pl), r))))) : (Fig8G Pt ℓ).Domain)).length := by
      change 9 * (pq.length + optBytesLen ad?) + 8 * ℓ ≤
        (false :: false :: false :: false ::
          (BitCodec.encode p ++ (((BitCodec.encode pn ++ (BitCodec.encode pq ++
            (BitCodec.encode salt ++ BitCodec.encode ad?))) ++ BitCodec.encode pl) ++
            BitCodec.encode r))).length
      cases ad? with
      | none =>
          simp only [List.length_cons, List.length_append, encode_bv8_list_len,
            encode_option_none_len, encode_plain_len, optBytesLen]
          omega
      | some ad =>
          simp only [List.length_cons, List.length_append, encode_bv8_list_len,
            encode_option_some_len, encode_plain_len, optBytesLen]
          omega
    have hsum : pq.length + optBytesLen ad? ≤ fsMCap ℓ := by
      dsimp only [fsMCap, sessSendMaxF8] at hfit ⊢
      omega
    change (pq.length ≤ fsMCap ℓ ∧ optBytesLen ad? ≤ fsMCap ℓ) ∧ True
    exact ⟨⟨by omega, by omega⟩, trivial⟩
  · -- `.ch`
    dsimp only [fig8QueryFit] at hfit
    rcases m0 with ⟨⟨pn0, pq0, salt0, ad0?⟩, pl0⟩
    rcases m1 with ⟨⟨pn1, pq1, salt1, ad1?⟩, pl1⟩
    have henc :
        9 * (pq0.length + optBytesLen ad0?) + 9 * (pq1.length + optBytesLen ad1?) + 16 * ℓ ≤
        (BitCodec.encode (Sum.inl (Sum.inl (Sum.inl (Sum.inr
          (p, ((⟨pn0, pq0, salt0, ad0?⟩, pl0), ((⟨pn1, pq1, salt1, ad1?⟩, pl1), r)))))) :
          (Fig8G Pt ℓ).Domain)).length := by
      change _ ≤
        (false :: false :: false :: true ::
          (BitCodec.encode p ++ ((((BitCodec.encode pn0 ++ (BitCodec.encode pq0 ++
            (BitCodec.encode salt0 ++ BitCodec.encode ad0?))) ++ BitCodec.encode pl0) ++
            (((BitCodec.encode pn1 ++ (BitCodec.encode pq1 ++
              (BitCodec.encode salt1 ++ BitCodec.encode ad1?))) ++ BitCodec.encode pl1) ++
              BitCodec.encode r))))).length
      cases ad0? <;> cases ad1? <;>
        (simp only [List.length_cons, List.length_append, encode_bv8_list_len,
          encode_option_none_len, encode_option_some_len, encode_plain_len, optBytesLen]; omega)
    have h0 : pq0.length + optBytesLen ad0? ≤ fsMCap ℓ := by
      dsimp only [fsMCap, sessSendMaxF8] at hfit ⊢; omega
    have h1 : pq1.length + optBytesLen ad1? ≤ fsMCap ℓ := by
      dsimp only [fsMCap, sessSendMaxF8] at hfit ⊢; omega
    change (pq0.length ≤ fsMCap ℓ ∧ optBytesLen ad0? ≤ fsMCap ℓ) ∧
      (pq1.length ≤ fsMCap ℓ ∧ optBytesLen ad1? ≤ fsMCap ℓ) ∧ True
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
  · -- `.dl`
    dsimp only [fig8QueryFit] at hfit
    rcases ct with ⟨idx, ⟨ser, tag⟩, salt⟩
    have henc : 9 * ser.length ≤
        (BitCodec.encode (Sum.inl (Sum.inl (Sum.inr (p, (hdr, (idx, ((ser, tag), salt)))))) :
          (Fig8G Pt ℓ).Domain)).length := by
      change 9 * ser.length ≤
        (false :: false :: true ::
          (BitCodec.encode p ++ (BitCodec.encode hdr ++
            (BitCodec.encode idx ++ ((BitCodec.encode ser ++ BitCodec.encode tag) ++
              BitCodec.encode salt))))).length
      simp only [List.length_cons, List.length_append, encode_bv8_list_len]
      omega
    dsimp only [fig8CtV, lctV, wireSaltCtV]
    exact ⟨hptOpt hdr.2, by dsimp only [fsWLen, sessQueryMaxF8] at hfit ⊢; omega⟩
  · -- `.ij`
    dsimp only [fig8QueryFit] at hfit
    rcases ct with ⟨idx, ⟨ser, tag⟩, salt⟩
    have henc : 9 * ser.length ≤
        (BitCodec.encode (Sum.inl (Sum.inr (p, (hdr, (idx, ((ser, tag), salt))))) :
          (Fig8G Pt ℓ).Domain)).length := by
      change 9 * ser.length ≤
        (false :: true ::
          (BitCodec.encode p ++ (BitCodec.encode hdr ++
            (BitCodec.encode idx ++ ((BitCodec.encode ser ++ BitCodec.encode tag) ++
              BitCodec.encode salt))))).length
      simp only [List.length_cons, List.length_append, encode_bv8_list_len]
      omega
    dsimp only [fig8CtV, lctV, wireSaltCtV]
    exact ⟨hptOpt hdr.2, by dsimp only [fsWLen, sessQueryMaxF8] at hfit ⊢; omega⟩
  · -- `.cr`
    exact trivial


end QinUnpack

/-! ## §2. `compileFsAtomic` `guardRed (ℓ < 10 ^ 6)` Wrapper -/

section CompileFsGuard

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
  {idOf : Party → IdentityKey} {lam : Pt}

/-- Lifts a `Fig8SimPkg` on the active `ℓ < 10 ^ 6` `compilePureAuxRed` branch across
`compileFsAtomic B0 R` (`guardRed (ℓ < 10 ^ 6)`), discharging the fallback via
`dummyRed_inlNone_fig8SimPkg`. -/
noncomputable def fig8SimPkg_compileFsAtomic
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
        (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
        (by omega))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt)))
    {Q_in : (Fig8G Pt ℓ).Domain → Prop}
    (hQinVal : ∀ t, Q_in t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t))
    {qFuel xI xS xF : ℕ}
    (B0 : ℕ) (R : _)
    (hReal : ℓ < 10 ^ 6 →
      Fig8SimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w (by omega) n q
        Ans qc Q_in qFuel xI xS xF
        (compilePureAuxRed (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
          (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)) :
    Fig8SimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w (by omega) n q
      Ans qc Q_in qFuel xI xS xF
      (compileFsAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) := by
  unfold compileFsAtomic
  exact Fig8SimPkg.guardRed (ℓ < 10 ^ 6)
    (compilePureAuxRed (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
      (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
    hReal fun _ =>
      (dummyRed_inlNone_fig8SimPkg hw64 hw192 C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) n q hfin qc Q_in hQinVal qFuel).mono_bounds
        (Nat.zero_le xI) (Nat.zero_le xS) (Nat.zero_le xF)

end CompileFsGuard

/-! ## §3. Total `v1SessionRedsHaltedClamped` Peelers (`#48 redFSPriv` & `#49 redFSPrivCoin`) -/

section ClampPeeler

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

omit [BitCodec Pt] in
/-- Unfolding `(v1SessionRedsHaltedClamped …).fig8.redFSPriv` when `qep ≤ q + 4`. -/
theorem clamped_redFSPriv_eq_of_le {qep : ℕ} (hqep : qep ≤ q + 4) (i : ℕ) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).fig8.redFSPriv i =
      (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam
        (qep + 1) q).redFSPriv i := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  rw [ite_eq_left_of_eq_true _ _ (eq_true hqep), v1SessionRedsHaltedRaw_eq]
  dsimp only
  rw [CryptoVerification.E2E.v1SessionRedsPaper_fig8]

omit [BitCodec Pt] in
/-- Unfolding `(v1SessionRedsHaltedClamped …).fig8.redFSPriv` when `q + 4 < qep`. -/
theorem clamped_redFSPriv_eq_of_gt {qep : ℕ} (hqep : q + 4 < qep) (i : ℕ) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).fig8.redFSPriv i =
      if i < q + 4 + 1 + 1 then
        (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam
          (q + 4 + 1) q).redFSPriv i
      else
        dummyFig8SmRed ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_le.mpr hqep)), v1SessionRedsHaltedRaw_eq]
  dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
  rw [CryptoVerification.E2E.v1SessionRedsPaper_fig8]

omit [BitCodec Pt] in
/-- Unfolding `(v1SessionRedsHaltedClamped …).fig8.redFSPrivCoin` when `qep ≤ q + 4`. -/
theorem clamped_redFSPrivCoin_eq_of_le {qep : ℕ} (hqep : qep ≤ q + 4) (i : ℕ) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).fig8.redFSPrivCoin i =
      (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam
        (qep + 1) q).redFSPrivCoin i := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  rw [ite_eq_left_of_eq_true _ _ (eq_true hqep), v1SessionRedsHaltedRaw_eq]
  dsimp only
  rw [CryptoVerification.E2E.v1SessionRedsPaper_fig8]

omit [BitCodec Pt] in
/-- Unfolding `(v1SessionRedsHaltedClamped …).fig8.redFSPrivCoin` when `q + 4 < qep`. -/
theorem clamped_redFSPrivCoin_eq_of_gt {qep : ℕ} (hqep : q + 4 < qep) (i : ℕ) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).fig8.redFSPrivCoin i =
      if i < q + 4 + 1 + 1 then
        (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam
          (q + 4 + 1) q).redFSPrivCoin i
      else
        dummyFig8SmRed ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_le.mpr hqep)), v1SessionRedsHaltedRaw_eq]
  dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
  rw [CryptoVerification.E2E.v1SessionRedsPaper_fig8]

/-- **Total clamp peeler (`Fig8SimPkg`)** for **`#48 redFSPriv`**: produces a `Fig8SimPkg` for
`(v1SessionRedsHaltedClamped … qep q).fig8.redFSPriv i` at **arbitrary** `qep : ℕ` given
`Fig8SimPkg` only for `fig8RedsInst` at `qep' ≤ q + 5` with `i < qep' + 1`. -/
noncomputable def fig8SimPkg_clamped_redFSPriv
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
        (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
        (by omega))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt)))
    {Q_in : (Fig8G Pt ℓ).Domain → Prop}
    (hQinVal : ∀ t, Q_in t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t))
    {qFuel xI xS xF : ℕ}
    (qep i : ℕ) (hi : i < qep + 1 + 1)
    (hBase : ∀ qep' : ℕ, qep' ≤ q + 5 → i < qep' + 1 →
      Fig8SimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w (by omega) n q
        Ans qc Q_in qFuel xI xS xF
        ((fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam
          qep' q).redFSPriv i)) :
    Fig8SimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w (by omega) n q
      Ans qc Q_in qFuel xI xS xF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).fig8.redFSPriv i) := by
  by_cases hqep : qep ≤ q + 4
  · rw [clamped_redFSPriv_eq_of_le hqep]
    exact hBase (qep + 1) (by omega) hi
  · rw [clamped_redFSPriv_eq_of_gt (Nat.lt_of_not_ge hqep)]
    exact Fig8SimPkg.ite _ (fun hm => hBase (q + 4 + 1) (by omega) hm) fun _ =>
      (dummyFig8SmRed_fig8SimPkg hw64 hw192 C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) n q hfin qc Q_in hQinVal qFuel).mono_bounds
        (Nat.zero_le xI) (Nat.zero_le xS) (Nat.zero_le xF)

/-- **Total clamp peeler (`Fig8SimPkg`)** for **`#49 redFSPrivCoin`**: produces a `Fig8SimPkg` for
`(v1SessionRedsHaltedClamped … qep q).fig8.redFSPrivCoin i` at **arbitrary** `qep : ℕ` given
`Fig8SimPkg` only for `fig8RedsInst` at `qep' ≤ q + 5` with `i < qep' + 1`. -/
noncomputable def fig8SimPkg_clamped_redFSPrivCoin
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
        (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
        (by omega))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt)))
    {Q_in : (Fig8G Pt ℓ).Domain → Prop}
    (hQinVal : ∀ t, Q_in t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t))
    {qFuel xI xS xF : ℕ}
    (qep i : ℕ) (hi : i < qep + 1 + 1)
    (hBase : ∀ qep' : ℕ, qep' ≤ q + 5 → i < qep' + 1 →
      Fig8SimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w (by omega) n q
        Ans qc Q_in qFuel xI xS xF
        ((fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam
          qep' q).redFSPrivCoin i)) :
    Fig8SimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w (by omega) n q
      Ans qc Q_in qFuel xI xS xF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).fig8.redFSPrivCoin i) := by
  by_cases hqep : qep ≤ q + 4
  · rw [clamped_redFSPrivCoin_eq_of_le hqep]
    exact hBase (qep + 1) (by omega) hi
  · rw [clamped_redFSPrivCoin_eq_of_gt (Nat.lt_of_not_ge hqep)]
    exact Fig8SimPkg.ite _ (fun hm => hBase (q + 4 + 1) (by omega) hm) fun _ =>
      (dummyFig8SmRed_fig8SimPkg hw64 hw192 C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) n q hfin qc Q_in hQinVal qFuel).mono_bounds
        (Nat.zero_le xI) (Nat.zero_le xS) (Nat.zero_le xF)

end ClampPeeler

end Computational.Proofs.WordRAM.Session.Fig8SimFsQinClamp
