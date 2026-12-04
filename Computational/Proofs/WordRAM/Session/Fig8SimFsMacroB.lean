/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8SimFsMacroA  -- proof-setup: allow-public-import base FS caps and fsCertAnsRe appear in exported certs
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynFsOps
import Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK
import Computational.Proofs.WordRAM.Session.RedFSAuthPosts

/-!
# FS Privacy Simulation `fsReceive`, Sampler, & Query Certs (`Session/Fig8SimFsMacroB`, SC3)

**Not trusted.** Part 2 of the modular `#48` (`redFSPriv`) / `#49` (`redFSPrivCoin`) simulation
suite:
- `fs_opMacro_fsRecv_sessOK` (`495 * n` slope, `w ≤ 192`).
- `fs_sampMacro_{bit,bv,i}_sessOK` and `fs_query_{cs,cr,tr,ch,dl,ij}_sessOK` on `fsQC`.
-/

public section

set_option autoImplicit false

open CryptoGames (Party)
open CryptoGames.CKA (CKASamp DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (Env IdKey fig8HdrT fsRecvStOfV fsRecvStT fsSendStOfV fsaeadHeaderIface lctOfV
  lctT lpubOfV)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.Fig8SimFsMacroB

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_prod_length encode_sum_inl
  encode_sum_inr)
open Computational.Proofs.SessionCostedFig8.Bundles (fsPureAuxBundle)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_none_len
  encode_option_some_len encode_plain_len)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (encode_lctOfV_len_eq encode_lpubOfV_len_eq encode_nat_len_le_of_lt_pow)
open Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynFsOps (fsRecvExpr_fits_of_head)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)

open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (optPtBitsLe)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK (FsHdr FsLct FsMsg FsRS FsSS)
open Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts (fsCertAns_gsuppFiniteAll fsQC_ch_XQ_le
  fsQC_cr_XQ_le fsQC_cs_XQ_le fsQC_dl_XQ_le fsQC_ij_XQ_le fsQC_tr_XQ_le fsQueryMacro_ch_sessOK
  fsQueryMacro_cr_sessOK fsQueryMacro_cs_sessOK fsQueryMacro_dl_sessOK fsQueryMacro_ij_sessOK
  fsQueryMacro_tr_sessOK fsReI fsSampMacro_sessOK_fsQC_opCap)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fsQC)
open Computational.Proofs.WordRAM.Session.Fig8SimFsMacroA (FsChalMsgOK fsCertAnsRe fsMCap fsPrimQB
  fsPrimQB_eqs fsTrRawCap fsWLen sessOK_with_envFits)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsHdrToQ)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (fsRecv_n_slope_exact)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (fitsBytesHead_of_ramWidthOK)
open Computational.Proofs.WordRAM.Session.RedFSAuthPosts (fsChalAnsA_at_proj)

section RecvAndQueries

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
  {idOf : Party → IdentityKey} {lam : Pt} {B0 : ℕ}

/-- Concrete `CKAOp.fsReceive B` `SessOK` on `fsCertAns` & `fsQC`
(`≤ 495 * n + 80000 * ℓ + 160000000000`, `495 * n < 600 * n`!). -/
theorem fs_opMacro_fsRecv_sessOK (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    {qep B : ℕ} (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hB0 : Fits w (B0 + maxForwardJumps)) (hB : Fits w B)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))) :
    SessOK w (aEnc ℓ Pt)
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W
      (fun ρ : Env [.prod fsRecvStT (.prod fig8HdrT lctT), .prod IdKey IdKey] =>
        let (rs, hdr, (_, wsc)) := envHd ρ
        Fits w (rs.2.1 + maxForwardJumps + 1) ∧ Fits w (B0 + maxForwardJumps) ∧
        wsc.1.1.length ≤ fsWLen ℓ n ∧ optPtBitsLe 512 hdr.2)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).opMacro (.fsReceive B)))
      (fun ρ res => ∀ rs' i' pub m, res = some (rs', (i', (pub, m))) →
        rs'.2.1 ≤ (envHd ρ).1.2.1 + maxForwardJumps + 1 ∧
        rs'.2.2.length ≤ min B0 (envHd ρ).1.2.2.length + maxForwardJumps ∧
        i' ≤ B ∧
        pub.2.1.length + optBytesLen pub.2.2.2 ≤ (envHd ρ).2.2.2.1.1.length + 8)
      (495 * n + 80000 * ℓ + 160000000000) := by
  have hw0 := pos_of_ramWordWindow hWin
  have hw192 := hWin.2
  have hHead := fitsBytesHead_of_ramWidthOK hWin hℓ hW
    (byteCap := 2 * fsWLen ℓ n + 80) (by dsimp only [fsWLen]; omega)
  generalize hqb : fsPrimQB (n := n) (q := q) hWin hPt hfin = qb
  have heq := fsPrimQB_eqs (n := n) (q := q) hWin hPt hfin qb hqb.symm
  clear hqb
  exact fsRecvExpr_fits_of_head (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) hWin.1 hWin.2 hℓ
    B0 B (fsWLen ℓ n) (495 * n + 80000 * ℓ + 160000000000) qb hB0 hB hHead (by
      rcases heq with ⟨hpt, hhmac, hder, _, _, _, hmacB, hmacS, hadecB, hadecS, _⟩
      rw [hpt, hhmac, hder, hmacB, hmacS, hadecB, hadecS]
      clear! qb
      have hSlope :
          1377 * (10 * (fsWLen ℓ n / 32)) + 1377 * ((fsWLen ℓ n + 8) / w) +
            (873 + max 873 873) * (fsWLen ℓ n + 8) ≤
            489 * (n + 32 * ℓ + 2360000) + 15000 :=
        fsRecv_n_slope_exact hWin.1 (by dsimp only [fsWLen]; omega)
      have hmaxPt : max 155000 (3164048 + w) = 3164048 + w := Nat.max_eq_right (by omega)
      rw [hmaxPt]
      have hL32 : 1377 * (2 * (ℓ / 32)) ≤ 2754 * ℓ := by omega
      omega)

/-! ### `fsSampMacro` & `fsQueryMacro` (`.cs`, `.cr`, `.tr`, `.ch`, `.dl`, `.ij`) on `fsQC` -/

theorem fs_sampMacro_bit_sessOK (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) :
    SessOK w (aEnc ℓ Pt)
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (sessDynKit hWin.1 hWin.2 RAMMacros.none
        (fsCertAns_gsuppFiniteAll hLaw w n q
          (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
            (pos_of_ramWordWindow hWin)))
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W
      (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).sampMacro CKASamp.bit))
      (fun _ _ => True) 6 :=
  (fsSampMacro_sessOK_fsQC_opCap hWin.1 hWin.2 RAMMacros.none n q hLaw hPt idOf B0
    ($ᵗ (BitVec 256)) (K_b := 512) (N_b := 0) le_rfl .bit).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl

theorem fs_sampMacro_bv_sessOK (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (s : CKASamp) (hs : s ≠ .i) :
    SessOK w (aEnc ℓ Pt)
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (sessDynKit hWin.1 hWin.2 RAMMacros.none
        (fsCertAns_gsuppFiniteAll hLaw w n q
          (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
            (pos_of_ramWordWindow hWin)))
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W
      (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).sampMacro s))
      (fun _ _ => True) 6 :=
  (fsSampMacro_sessOK_fsQC_opCap hWin.1 hWin.2 RAMMacros.none n q hLaw hPt idOf B0
    ($ᵗ (BitVec 256)) (K_b := 512) (N_b := 0) le_rfl s).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by cases s <;> simp_all)

theorem fs_sampMacro_i_sessOK (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) :
    SessOK w (aEnc ℓ Pt)
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (sessDynKit hWin.1 hWin.2 RAMMacros.none
        (fsCertAns_gsuppFiniteAll hLaw w n q
          (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
            (pos_of_ramWordWindow hWin)))
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W
      (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).sampMacro CKASamp.i))
      (fun _ (ir : Pt) => (BitCodec.encode ir).length ≤ 512) 160000 := by
  have hw192 := hWin.2
  exact (fsSampMacro_sessOK_fsQC_opCap hWin.1 hWin.2 RAMMacros.none n q hLaw hPt idOf B0
    ($ᵗ (BitVec 256)) (K_b := 512) (N_b := 0) le_rfl .i).conseq
    (fun _ h => h) (fun _ ir _ _ => hPt ir) (by dsimp only; omega)

theorem fs_query_cs_sessOK (hWin : RAMWordWindow w)
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))) :
    SessOK w (aEnc ℓ Pt)
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W
      (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).queryMacro FSHdrTag.cs))
      (fun _ (y : Option FsSS) => ∀ ss, y = some ss → ss.2 ≤ fsCapNat) 300000 := by
  have hw192 := hWin.2
  exact fsQueryMacro_cs_sessOK C K Dh encPt encT decT idOf lam B0 ($ᵗ (BitVec 256))
    (A := fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
    (Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W)
    (P := fun _ _ => True)
    (Q := fun _ _ (y : Option FsSS) => ∀ ss, y = some ss → ss.2 ≤ fsCapNat)
    (B := 300000)
    (fun _ _ => (fsQC_cs_XQ_le (pos_of_ramWordWindow hWin) n q).trans (by omega))
    (fun _ y _ hy => by
      obtain ⟨_, hval, hnat⟩ := fsChalAnsA_at_proj (capPrim := 0) .cs hy
      exact ⟨hval, fun ss hss => by subst hss; have hlt : ss.2 < fsCapNat + 1 := hnat.2; omega⟩)

theorem fs_query_cr_sessOK (hWin : RAMWordWindow w)
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))) :
    SessOK w (aEnc ℓ Pt)
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W
      (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).queryMacro FSHdrTag.cr))
      (fun _ (y : Option (FsSS × FsRS)) => ∀ ss rs, y = some (ss, rs) →
        ss.2 ≤ fsCapNat ∧ rs.2.1 ≤ fsCapNat ∧
        (BitCodec.encode (fsRecvStOfV (ℓ := ℓ) (Pt := Pt) rs)).length ≤ fsAnsCap ℓ q n .cr)
      (23000000000 * (q + 3) + 2000) := by
  have hw192 := hWin.2
  have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  exact fsQueryMacro_cr_sessOK C K Dh encPt encT decT idOf lam B0 ($ᵗ (BitVec 256))
    (A := fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
    (Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W)
    (P := fun _ _ => True)
    (Q := fun _ _ (y : Option (FsSS × FsRS)) => ∀ ss rs, y = some (ss, rs) →
      ss.2 ≤ fsCapNat ∧ rs.2.1 ≤ fsCapNat ∧
      (BitCodec.encode (fsRecvStOfV (ℓ := ℓ) (Pt := Pt) rs)).length ≤ fsAnsCap ℓ q n .cr)
    (B := 23000000000 * (q + 3) + 2000)
    (fun _ _ => (fsQC_cr_XQ_le (pos_of_ramWordWindow hWin) n q).trans (by generalize fsQ q = fq at hfsQ ⊢; omega))
    (fun _ y _ hy => by
      obtain ⟨hlen, hval, hnat⟩ := fsChalAnsA_at_proj (capPrim := 0) .cr hy
      refine ⟨hval, fun ss rs hsr => ?_⟩
      subst hsr
      have h1 : ss.2 < fsCapNat + 1 := hnat.1.2
      have h2 : rs.2.1 < fsCapNat + 1 := hnat.2.2.1
      change (BitCodec.encode (some (fsSendStOfV (ℓ := ℓ) (Pt := Pt) ss,
        fsRecvStOfV (ℓ := ℓ) (Pt := Pt) rs))).length ≤ fsAnsCap ℓ q n .cr at hlen
      rw [encode_option_some_len, encode_prod_length] at hlen; dsimp only at hlen
      generalize fsAnsCap ℓ q n .cr = capCr at hlen ⊢
      exact ⟨by omega, by omega, by omega⟩)

@[expose] def FsTrPre (ℓ : ℕ) (x : ((fsaeadHeaderIface ℓ Pt).dom .tr).denote) : Prop :=
  optPtBitsLe 512 x.1.2 ∧ x.2.1.2.1.length ≤ fsMCap ℓ ∧ optBytesLen x.2.1.2.2.2 ≤ fsMCap ℓ

@[expose] def FsChPre (ℓ : ℕ) (x : ((fsaeadHeaderIface ℓ Pt).dom .ch).denote) : Prop :=
  optPtBitsLe 512 x.1.2 ∧
  x.2.1.1.2.1.length ≤ fsMCap ℓ ∧ optBytesLen x.2.1.1.2.2.2 ≤ fsMCap ℓ ∧
  x.2.2.1.2.1.length ≤ fsMCap ℓ ∧ optBytesLen x.2.2.1.2.2.2 ≤ fsMCap ℓ

@[expose] def FsDlIjPre (ℓ n : ℕ) (x : FsHdr Pt × FsLct) : Prop :=
  optPtBitsLe 512 x.1.2 ∧ x.2.2.1.1.length ≤ fsWLen ℓ n

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem encode_hdr_len_le_901 (hw192 : w ≤ 192)
    (hdr : FsHdr Pt) (hep : Fits w hdr.1) (ht : optPtBitsLe 512 hdr.2) :
    (BitCodec.encode hdr).length ≤ 901 := by
  rcases hdr with ⟨ep, t?⟩
  rw [encode_prod_length]
  have h1 := encode_nat_len_le_of_lt_pow (k := 192) (lt_of_lt_of_le hep (Nat.pow_le_pow_right (by omega) hw192))
  cases t? with
  | none => rw [encode_option_none_len]; omega
  | some p => rw [encode_option_some_len]; dsimp only [optPtBitsLe] at ht; omega

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem encode_msg_len_le (m : FsMsg ℓ)
    (hpq : m.1.2.1.length ≤ fsMCap ℓ) (had : optBytesLen m.1.2.2.2 ≤ fsMCap ℓ) :
    (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1, m.2)).length ≤ 18 * fsMCap ℓ + 8 * ℓ + 300 := by
  rcases m with ⟨⟨pn, pq, salt, ad?⟩, pl⟩
  dsimp only at hpq had; rw [encode_prod_length, encode_lpubOfV_len_eq, encode_plain_len]
  cases ad? <;> dsimp only [optBytesLen] at had ⊢ <;> omega

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem encode_lct_len_le (hw192 : w ≤ 192)
    (ct : FsLct) (hidx : Fits w ct.1) (hwsc : ct.2.1.1.length ≤ fsWLen ℓ n) :
    (BitCodec.encode (lctOfV (ℓ := ℓ) (Pt := Pt) ct)).length ≤ 9 * fsWLen ℓ n + 710 := by
  rcases ct with ⟨idx, ⟨⟨raw, tag⟩, salt⟩⟩
  dsimp only at hidx hwsc; rw [encode_lctOfV_len_eq]
  have h1 := encode_nat_len_le_of_lt_pow (k := 192) (lt_of_lt_of_le hidx (Nat.pow_le_pow_right (by omega) hw192))
  omega

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem trCh_ans_post (ct : FsLct) (h1 : ct.1 < fsCapNat + 1)
    (hlen : (BitCodec.encode (some (lctOfV (ℓ := ℓ) (Pt := Pt) ct))).length ≤ 48 * ℓ + 2 ^ 25) :
    ct.1 ≤ fsCapNat ∧ ct.2.1.1.length ≤ fsTrRawCap ℓ := by
  rcases ct with ⟨idx, ⟨⟨raw, tag⟩, salt⟩⟩
  rw [encode_option_some_len, encode_lctOfV_len_eq] at hlen
  dsimp only [fsTrRawCap] at hlen ⊢; exact ⟨by omega, by omega⟩

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem dlIj_ans_post (idx : ℕ) (m : FsMsg ℓ)
    (hlen : (true :: true :: (BitCodec.encode idx ++
        (true :: (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1) ++ BitCodec.encode m.2)))).length ≤
      2 * n + 48 * ℓ + 2 ^ 25) :
    FsChalMsgOK ℓ n m := by
  rcases m with ⟨⟨pn, pq, salt, ad?⟩, pl⟩
  rw [List.length_cons, List.length_cons, List.length_append, List.length_cons,
    List.length_append, encode_lpubOfV_len_eq, encode_plain_len] at hlen
  cases ad? <;> (simp only [FsChalMsgOK] at hlen ⊢; omega)

theorem fs_query_tr_sessOK (hWin : RAMWordWindow w)
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))) :
    SessOK w (aEnc ℓ Pt)
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W
      (fun ρ => FsTrPre ℓ (envHd ρ))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).queryMacro FSHdrTag.tr))
      (fun _ (y : Option FsLct) => ∀ ct, y = some ct →
        ct.1 ≤ fsCapNat ∧ ct.2.1.1.length ≤ fsTrRawCap ℓ)
      (10000 * ℓ + 2600000000) := by
  have hw0 := pos_of_ramWordWindow hWin; have hw192 := hWin.2
  refine sessOK_with_envFits fun ρ₀ hρ₀ => ?_
  rcases ρ₀ with _ | ⟨x₀, _⟩
  exact (fsQueryMacro_tr_sessOK C K Dh encPt encT decT idOf lam B0 ($ᵗ (BitVec 256))
    (A := fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam hw0)
    (Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin (fsQC C K Dh encPt encT decT lam w hw0 n q)).W)
    (P := fun x _ => x = x₀ ∧ FsTrPre ℓ x)
    (Q := fun _ _ (y : Option FsLct) => ∀ ct, y = some ct → ct.1 ≤ fsCapNat ∧ ct.2.1.1.length ≤ fsTrRawCap ℓ)
    (B := 10000 * ℓ + 2600000000)
    (fun x _ ⟨hx, htr⟩ => by
      subst hx
      have hxq := fsQC_tr_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 n q x
      have hql : (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .tr x) : (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤
          18 * fsMCap ℓ + 8 * ℓ + 1220 := by
        rcases x with ⟨hdr, m⟩; dsimp only [fsHdrToQ]; simp only [encode_sum_inr, encode_sum_inl, List.length_cons]
        rw [encode_prod_length]; dsimp only
        have := encode_hdr_len_le_901 hw192 hdr hρ₀.1.1.1 htr.1
        have := encode_msg_len_le (Pt := Pt) m htr.2.1 htr.2.2; omega
      refine hxq.trans ?_; dsimp only [fsMCap] at hql
      generalize (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .tr x) : (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length = Lq at hql ⊢; omega)
    (fun _ _ y _ hy => by
      obtain ⟨hlen, hval, hnat⟩ := fsChalAnsA_at_proj (capPrim := 0) .tr hy
      exact ⟨hval, fun ct hct => by subst hct; exact trCh_ans_post ct hnat.1 hlen⟩)).conseq
    (fun _ ⟨hEq, htr⟩ => ⟨by subst hEq; rfl, htr⟩) (fun _ _ _ h => h) le_rfl

theorem fs_query_ch_sessOK (hWin : RAMWordWindow w)
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))) :
    SessOK w (aEnc ℓ Pt)
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W
      (fun ρ => FsChPre ℓ (envHd ρ))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).queryMacro FSHdrTag.ch))
      (fun _ (y : Option FsLct) => ∀ ct, y = some ct →
        ct.1 ≤ fsCapNat ∧ ct.2.1.1.length ≤ fsTrRawCap ℓ)
      (16000 * ℓ + 2800000000) := by
  have hw0 := pos_of_ramWordWindow hWin; have hw192 := hWin.2
  refine sessOK_with_envFits fun ρ₀ hρ₀ => ?_
  rcases ρ₀ with _ | ⟨x₀, _⟩
  exact (fsQueryMacro_ch_sessOK C K Dh encPt encT decT idOf lam B0 ($ᵗ (BitVec 256))
    (A := fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam hw0)
    (Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin (fsQC C K Dh encPt encT decT lam w hw0 n q)).W)
    (P := fun x _ => x = x₀ ∧ FsChPre ℓ x)
    (Q := fun _ _ (y : Option FsLct) => ∀ ct, y = some ct → ct.1 ≤ fsCapNat ∧ ct.2.1.1.length ≤ fsTrRawCap ℓ)
    (B := 16000 * ℓ + 2800000000)
    (fun x _ ⟨hx, hch⟩ => by
      subst hx
      have hxq := fsQC_ch_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 n q x
      have hql : (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .ch x) : (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤
          36 * fsMCap ℓ + 16 * ℓ + 1520 := by
        rcases x with ⟨hdr, m0, m1⟩; dsimp only [fsHdrToQ]; simp only [encode_sum_inr, encode_sum_inl, List.length_cons]
        rw [encode_prod_length (hdr, _), encode_prod_length ((lpubOfV m0.1, m0.2), _)]; dsimp only
        have := encode_hdr_len_le_901 hw192 hdr hρ₀.1.1.1 hch.1
        have := encode_msg_len_le (Pt := Pt) m0 hch.2.1 hch.2.2.1
        have := encode_msg_len_le (Pt := Pt) m1 hch.2.2.2.1 hch.2.2.2.2; omega
      refine hxq.trans ?_; dsimp only [fsMCap] at hql
      generalize (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .ch x) : (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length = Lq at hql ⊢; omega)
    (fun _ _ y _ hy => by
      obtain ⟨hlen, hval, hnat⟩ := fsChalAnsA_at_proj (capPrim := 0) .ch hy
      exact ⟨hval, fun ct hct => by subst hct; exact trCh_ans_post ct hnat.1 hlen⟩)).conseq
    (fun _ ⟨hEq, hch⟩ => ⟨by subst hEq; rfl, hch⟩) (fun _ _ _ h => h) le_rfl

theorem fs_query_dl_sessOK (hWin : RAMWordWindow w)
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))) :
    SessOK w (aEnc ℓ Pt)
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W
      (fun ρ => FsDlIjPre ℓ n (envHd ρ))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).queryMacro FSHdrTag.dl))
      (fun _ (y : Option (Unit ⊕ (ℕ × Option (FsMsg ℓ)))) => ∀ idx mo', y = some (.inr (idx, mo')) →
        idx ≤ fsCapNat ∧ ∀ m, mo' = some m → FsChalMsgOK ℓ n m)
      (340 * n + 10000 * ℓ + 3000000000) := by
  have hw0 := pos_of_ramWordWindow hWin; have hw192 := hWin.2
  refine sessOK_with_envFits fun ρ₀ hρ₀ => ?_
  rcases ρ₀ with _ | ⟨x₀, _⟩
  exact (fsQueryMacro_dl_sessOK C K Dh encPt encT decT idOf lam B0 ($ᵗ (BitVec 256))
    (A := fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam hw0)
    (Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin (fsQC C K Dh encPt encT decT lam w hw0 n q)).W)
    (P := fun x _ => x = x₀ ∧ FsDlIjPre ℓ n x)
    (Q := fun _ _ (y : Option (Unit ⊕ (ℕ × Option (FsMsg ℓ)))) =>
      ∀ idx mo', y = some (.inr (idx, mo')) → idx ≤ fsCapNat ∧ ∀ m, mo' = some m → FsChalMsgOK ℓ n m)
    (B := 340 * n + 10000 * ℓ + 3000000000)
    (fun x _ ⟨hx, hdl⟩ => by
      subst hx
      have hxq := fsQC_dl_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 n q x
      have hql : (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .dl x) : (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤
          9 * fsWLen ℓ n + 1620 := by
        rcases x with ⟨hdr, ct⟩; dsimp only [fsHdrToQ]; simp only [encode_sum_inr, encode_sum_inl, List.length_cons]
        rw [encode_prod_length]; dsimp only
        have := encode_hdr_len_le_901 hw192 hdr hρ₀.1.1.1 hdl.1
        have := encode_lct_len_le (Pt := Pt) hw192 ct hρ₀.1.2.1 hdl.2; omega
      refine hxq.trans ?_; dsimp only [fsWLen] at hql
      generalize (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .dl x) : (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length = Lq at hql ⊢; omega)
    (fun _ _ y _ hy => by
      obtain ⟨hlen, hval, hnat⟩ := fsChalAnsA_at_proj (capPrim := 0) .dl hy
      exact ⟨hval, fun idx mo' hy' => by subst hy'; have h1 : idx < fsCapNat + 1 := hnat.1; exact ⟨by omega, fun m hm => by subst hm; exact dlIj_ans_post (Pt := Pt) idx m hlen⟩⟩)).conseq
    (fun _ ⟨hEq, hdl⟩ => ⟨by subst hEq; rfl, hdl⟩) (fun _ _ _ h => h) le_rfl

theorem fs_query_ij_sessOK (hWin : RAMWordWindow w)
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))) :
    SessOK w (aEnc ℓ Pt)
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W
      (fun ρ => FsDlIjPre ℓ n (envHd ρ))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).queryMacro FSHdrTag.ij))
      (fun _ (y : Option (Unit ⊕ (ℕ × Option (FsMsg ℓ)))) => ∀ idx mo', y = some (.inr (idx, mo')) →
        idx ≤ fsCapNat ∧ ∀ m, mo' = some m → FsChalMsgOK ℓ n m)
      (340 * n + 10000 * ℓ + 3000000000) := by
  have hw0 := pos_of_ramWordWindow hWin; have hw192 := hWin.2
  refine sessOK_with_envFits fun ρ₀ hρ₀ => ?_
  rcases ρ₀ with _ | ⟨x₀, _⟩
  exact (fsQueryMacro_ij_sessOK C K Dh encPt encT decT idOf lam B0 ($ᵗ (BitVec 256))
    (A := fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam hw0)
    (Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin (fsQC C K Dh encPt encT decT lam w hw0 n q)).W)
    (P := fun x _ => x = x₀ ∧ FsDlIjPre ℓ n x)
    (Q := fun _ _ (y : Option (Unit ⊕ (ℕ × Option (FsMsg ℓ)))) =>
      ∀ idx mo', y = some (.inr (idx, mo')) → idx ≤ fsCapNat ∧ ∀ m, mo' = some m → FsChalMsgOK ℓ n m)
    (B := 340 * n + 10000 * ℓ + 3000000000)
    (fun x _ ⟨hx, hij⟩ => by
      subst hx
      have hxq := fsQC_ij_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 n q x
      have hql : (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .ij x) : (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤
          9 * fsWLen ℓ n + 1620 := by
        rcases x with ⟨hdr, ct⟩; dsimp only [fsHdrToQ]; simp only [encode_sum_inr, List.length_cons]
        rw [encode_prod_length]; dsimp only
        have := encode_hdr_len_le_901 hw192 hdr hρ₀.1.1.1 hij.1
        have := encode_lct_len_le (Pt := Pt) hw192 ct hρ₀.1.2.1 hij.2; omega
      refine hxq.trans ?_; dsimp only [fsWLen] at hql
      generalize (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .ij x) : (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length = Lq at hql ⊢; omega)
    (fun _ _ y _ hy => by
      obtain ⟨hlen, hval, hnat⟩ := fsChalAnsA_at_proj (capPrim := 0) .ij hy
      exact ⟨hval, fun idx mo' hy' => by subst hy'; have h1 : idx < fsCapNat + 1 := hnat.1; exact ⟨by omega, fun m hm => by subst hm; exact dlIj_ans_post (Pt := Pt) idx m hlen⟩⟩)).conseq
    (fun _ ⟨hEq, hij⟩ => ⟨by subst hEq; rfl, hij⟩) (fun _ _ _ h => h) le_rfl

end RecvAndQueries

end Computational.Proofs.WordRAM.Session.Fig8SimFsMacroB
