/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import ckaOpMacro appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOps  -- proof-setup: allow-public-import PrimQueryBnd, FitsBytesHead, and optBytesLen appear in exported signatures
import Computational.Proofs.WordRAM.Session.Fig8CkaFsRecvLift

/-!
# Lifted `SessOK` Certificate for `fsRecvExpr` (`OuterDFPrngOpsRecv`)

**Not trusted.** Completes the 16th `CKAOp` macro certificate (`fsRecvExpr_ok` for `.fsReceive B`),
delegating directly to `Fig8CkaFsRecvLift.fsRecvExpr_core`, game-parametric in
`{ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}`,
answer predicate `A`, and site cost model `Wd`, for shared reuse across `#54`–`#59`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey currentVersion maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (dummyKey)
open CryptoVerification.E2E (Bytes vecU8)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (Env IdKey Iface atomicSessionOps atomicSig fig8HdrT fsRecvStT lctT lpubT toLEBytes)

namespace Computational.Proofs.WordRAM.Session.OuterDFPrngOpsRecv

open Computational.Proofs.ReductionDsl.Fig8Atomic (fsRecvExpr toLEBytes8_length)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaOpMacro)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8CkaFsRecvLift (fsRecvExpr_core)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (FitsBytesHead PrimQueryBnd fitsBytesHead_bytes
  fitsBytesHead_io fitsBytesHead_plain fits_const_le fits_mono optBytesLen qb_aeadDec_joint_le
  qb_bv256Eq_le qb_bytesAppend8_le qb_bytesLit1_le qb_bytesLit8_le qb_pbytesLit32_le qb_pkEq_le
  qb_pkOfPbytes_le qb_signalMsgParse_le qb_u32Eq_le qb_u32Lit0_le qb_u32OfNat_le qb_u64LeBytes_le
  qb_u8Eq_le qb_u8Lit_le)

section FsRecvMacro

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

local notation "lRE" => liftReE C K Dh encPt encT decT lam

private theorem dummyKey_vecU8_len : (vecU8 dummyKey.bytes).length = 32 := by
  have htu : ∀ l : List (BitVec 8), (CryptoVerification.E2E.toU8 l).length = l.length := fun l => by
    induction l with | nil => rfl | cons _ _ _ => simp [CryptoVerification.E2E.toU8]
  rw [vecU8, htu]; exact dummyKey.bytes.toList_length

/-- **`fsRecvExpr B0 B` (CKAOp `.fsReceive B`)**: delegates directly to
`Fig8CkaFsRecvLift.fsRecvExpr_core` (`signalMsgParse_eval_sum_le`, `25,001` chain steps, exact
output invariants `rs'.2.1 < 2 ^ 60`, `∀ p ∈ rs'.2.2, p.1 < 2 ^ 60`, `idx' ≤ B`, `idx' < 2 ^ 60`,
`pub.2.1.length + optBytesLen pub.2.2.2 ≤ serB + 8`). -/
theorem fsRecvExpr_ok (hw : 64 ≤ w) (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) (B0 B serB : ℕ)
    (hB0 : Fits w (B0 + maxForwardJumps)) (hB : Fits w B)
    {P : Env [.prod fsRecvStT (.prod fig8HdrT lctT), .prod IdKey IdKey] → Prop}
    (hser : ∀ ρ, P ρ → (envHd ρ).2.2.2.1.1.length ≤ serB) (hidx : ∀ ρ, P ρ → (envHd ρ).2.2.1 < 2 ^ 60)
    (hlast : ∀ ρ, P ρ → (envHd ρ).1.2.1 < 2 ^ 60) (hsk : ∀ ρ, P ρ → ∀ p ∈ (envHd ρ).1.2.2, p.1 < 2 ^ 60)
    (hHead : FitsBytesHead w ℓ (2 * serB + 80)) : SessOK w (aEnc ℓ Pt) A Wd P
      (lRE I hw0 (fsRecvExpr ℓ Pt C Dh encPt encT lam B0 B))
      (fun ρ y => match y with
        | none => True
        | some (rs', (idx', (pub, _))) =>
            rs'.2.1 < 2 ^ 60 ∧
            (∀ p ∈ rs'.2.2, p.1 < 2 ^ 60) ∧
            rs'.2.2.length ≤ min B0 (envHd ρ).1.2.2.length + maxForwardJumps ∧
            idx' ≤ B ∧
            idx' < 2 ^ 60 ∧
            pub.2.1.length + optBytesLen pub.2.2.2 ≤ serB + 8)
      (2 * (1377 * (ℓ / 32)) + 1377 * (10 * (serB / 32)) + 1377 * ((serB + 8) / w) +
        (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (serB + 8) +
        25001 * (2 * qb.qHmac1 + 20000) +
        qb.qDerive + max 160000 qb.qPtEnc + qb.qMacBase + qb.qAesDecBase + 510000) :=
  (fsRecvExpr_core hw B0 B hB (PtPre := fun _ => True) (IdxPre := fun i => i < 2 ^ 60) (wLen := serB)
    (fitsBytesHead_plain hw hHead)
    (fitsBytesHead_bytes hw hHead (by omega))
    (fitsBytesHead_io hHead (by omega))
    (fitsBytesHead_io hHead (by omega))
    (fitsBytesHead_io hHead (by omega))
    (qb_bytesLit1_le qb _) (qb_bytesLit1_le qb _) (fun k s hs => qb.ok_hmac1 k s hs.le)
    (fun p => qb_bv256Eq_le qb p) (qb_bytesLit8_le qb)
    (fun ser hs => qb_bytesAppend8_le qb ser (List.replicate 8 0#8) hs List.length_replicate)
    (fun ser hs => qb_signalMsgParse_le qb ser hs)
    (qb_u32Lit0_le qb) (fun x => qb.ok_derive x) (fun tag => qb_u64LeBytes_le qb tag)
    (fun ser tag hs => qb_bytesAppend8_le qb ser (toLEBytes 8 tag) hs (toLEBytes8_length tag))
    (qb_pbytesLit32_le qb _ dummyKey_vecU8_len)
    (qb_pkOfPbytes_le qb _ dummyKey_vecU8_len)
    (fun p _ => qb.ok_ptEnc p) (qb_u8Lit_le qb currentVersion)
    (fun p => qb_u8Eq_le qb p) (fun p => qb_pkEq_le qb p) (fun p => qb_u32Eq_le qb p)
    (fun i _ hi' => qb_u32OfNat_le qb (Nat.lt_of_le_of_lt (Nat.sub_le i 1) hi'))
    (fun ser tag ct pqP adP? pqPub adPub? idS idR macKey encKey iv hs hsum _ _ =>
      qb_aeadDec_joint_le qb ser tag ct pqP adP? pqPub adPub? idS idR macKey encKey iv hs hsum)).conseq
    (fun ρ h => ⟨fits_mono (Nat.add_le_add_right (Nat.add_le_add_right (le_of_lt (hlast ρ h)) _) 1)
        (fits_const_le hw (by unfold maxForwardJumps; norm_num : 2 ^ 60 + maxForwardJumps + 1 < 2 ^ 64)),
      hB0, hser ρ h, hidx ρ h, by
        have hp : ∀ x : Option Pt, Fig8CkaOpLift.optPtPred (fun _ => True) x := fun x => by cases x <;> trivial
        exact hp _⟩)
    (fun ρ y hp hy => by
      cases y with
      | none => trivial
      | some val =>
        rcases val with ⟨rs', idx', pub, m⟩
        have h := hy rs' idx' pub m rfl
        have hidx0 := hidx ρ hp
        have hlast0 := hlast ρ hp
        refine ⟨lt_of_le_of_lt h.1 (max_lt hlast0 hidx0),
          fun p hpm => (h.2.1 p hpm).elim (hsk ρ hp p) (fun hlt => lt_trans hlt hidx0),
          h.2.2.2.1, h.2.2.2.2.1, lt_of_le_of_lt h.2.2.2.2.2.1 hidx0,
          le_trans h.2.2.2.2.2.2 (Nat.add_le_add_right (hser ρ hp) 8)⟩)
    (by
      have hmf : maxForwardJumps + 1 = 25001 := rfl
      rw [hmf]
      have h1 : 25001 * (10000 + 10000 + 2 * qb.qHmac1) = 25001 * (2 * qb.qHmac1 + 20000) := by ring
      omega)

/-- Direct `CkaOpCerts.fsReceive` (`FsRecvPre`/`FsRecvPost` at `.fsReceive B`) wrapper over
`fsRecvExpr_ok`, game-parametric in `{ιW} {W} {I}` (specialize `I := ckaTargetIface ℓ Pt` or
`prngTargetIface ℓ Pt` or `fsTargetIface ℓ Pt`). -/
theorem ckaOpMacro_fsReceive_ok (hw : 64 ≤ w) (idOf : Party → IdentityKey)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) (B0 B serB BfsRecv : ℕ)
    (hB0 : Fits w (B0 + maxForwardJumps)) (hB : Fits w B) (hHead : FitsBytesHead w ℓ (2 * serB + 80))
    {FsRecvPre : ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ×
      (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) → Prop}
    {FsRecvPost : ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) →
      Option ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × ℕ × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)) → Prop}
    (hPre : ∀ x, FsRecvPre x → x.2.2.2.1.1.length ≤ serB ∧ x.2.2.1 < 2 ^ 60 ∧ x.1.2.1 < 2 ^ 60 ∧
        ∀ p ∈ x.1.2.2, p.1 < 2 ^ 60)
    (hPost : ∀ x rs' idx' pub m, FsRecvPre x → rs'.2.1 < 2 ^ 60 → (∀ p ∈ rs'.2.2, p.1 < 2 ^ 60) →
      rs'.2.2.length ≤ min B0 x.1.2.2.length + maxForwardJumps →
      idx' ≤ B → idx' < 2 ^ 60 →
      pub.2.1.length + optBytesLen pub.2.2.2 ≤ serB + 8 →
      FsRecvPost x (some (rs', (idx', (pub, m)))))
    (hNone : ∀ x, FsRecvPre x → FsRecvPost x none)
    (hBnd : 2 * (1377 * (ℓ / 32)) + 1377 * (10 * (serB / 32)) + 1377 * ((serB + 8) / w) +
      (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (serB + 8) +
      25001 * (2 * qb.qHmac1 + 20000) +
      qb.qDerive + max 160000 qb.qPtEnc + qb.qMacBase + qb.qAesDecBase + 510000 ≤ BfsRecv) :
    SessOK w (aEnc ℓ Pt) A Wd (fun ρ => FsRecvPre (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B))
      (lRE I hw0 (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 (.fsReceive B)))
      (fun ρ y => FsRecvPost (envHd ρ) y) BfsRecv := by
  change SessOK w (aEnc ℓ Pt) A Wd (fun ρ => FsRecvPre (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B))
    (lRE I hw0 (fsRecvExpr ℓ Pt C Dh encPt encT lam B0 B)) (fun ρ y => FsRecvPost (envHd ρ) y) BfsRecv
  refine (fsRecvExpr_ok hw qb B0 B serB hB0 hB (fun ρ h => (hPre (envHd ρ) h.1).1)
    (fun ρ h => (hPre (envHd ρ) h.1).2.1) (fun ρ h => (hPre (envHd ρ) h.1).2.2.1)
    (fun ρ h => (hPre (envHd ρ) h.1).2.2.2) hHead).conseq (fun _ h => h) ?_ hBnd
  intro ρ y hp hy
  cases y with
  | none => exact hNone (envHd ρ) hp.1
  | some val =>
    rcases val with ⟨rs', idx', pub, m⟩
    exact hPost (envHd ρ) rs' idx' pub m hp.1 hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2.1 hy.2.2.2.2.2

end FsRecvMacro

end Computational.Proofs.WordRAM.Session.OuterDFPrngOpsRecv
