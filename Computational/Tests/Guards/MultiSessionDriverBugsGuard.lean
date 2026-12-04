/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.ModelIface
public import Computational.Specifications.Game.StatementPq

/-!
# Multi-Session Driver Regression Guards

**Checked by Lean.** Regression guards for the three multi-session driver fixes across
`BinaryHarnessNative.lean`, `ModelIface.lean`, and `StatementPq.lean`:

1. **Post-accept SPK reveal (`DEV-C17`)**: `bhDrvInstClean` and `bhE2EDrvInstClean` remain `true`
   after a post-accept `revealSpkSk` (`im.bobAccepted = true`), while pre-accept SPK reveals
   (`im.bobAccepted = false`) still mark the instance unclean.
2. **Cross-instance OPK consumption (`DEV-C20`)**:
   - `bhOpkAvailable` rejects an OPK already allocated to a promoted instance (`startDR → startDR`)
     or previously consumed by `acceptOPK` (`acceptOPK → startDR`).
   - `bhDrvKeyInd` and `bhE2EDrvImplWith` refuse `acceptOPK` for an OPK already allocated to a
     promoted instance (`startDR → acceptOPK`), without mutating state.
   - `bhDrvMirror` and `bhE2EMirror` record `acceptOPK` consumption in `consumedOpks`.
   - `cliDrvStartM` rejects a consumed OPK entry (`oe.consumed = true`) without invoking
     `cliPqInitM` or mutating driver / `KeyInd` state.
3. **Failed `testSession` in `compositionLocalStart`**: when `testSession` returns a non-`.drKeyResp`
   response, `compositionLocalStart` returns `(none, { σ with st := st1 })` directly without
   invoking `revealSpkSk` or mutating driver state.
-/

@[expose] public section

set_option autoImplicit false

namespace CryptoVerification.E2E.Guards.MultiSessionDriverBugs

open OracleSpec OracleComp
open CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.SignalSession

variable {S : SignalPqxdh.Setup}

/-! ## 1. Post-accept SPK reveal (`DEV-C17`) -/

theorem bhDrvInstClean_postAccept_spkReveal {ℓ : ℕ} (ds : ModelDriverState S ℓ) (i : ℕ)
    (bi : ModelDriverInstance S ℓ) (im : ModelDriverInstanceMeta S)
    (hbi : ds.bhInsts[i]? = some bi) (him : ds.instMeta[i]? = some im)
    (hinit : (bhDrvSessionInitPrin? bi.sid).isSome = true)
    (hik : im.ikACorrAtAccept = false) (hacc : im.bobAccepted = true) :
    bhDrvInstClean { ds with revealedSpks := bi.respSlot :: ds.revealedSpks } i = true := by
  simp [bhDrvInstClean, hbi, him, hinit, hik, hacc]

theorem bhDrvInstClean_preAccept_spkReveal {ℓ : ℕ} (ds : ModelDriverState S ℓ) (i : ℕ)
    (bi : ModelDriverInstance S ℓ) (im : ModelDriverInstanceMeta S)
    (hbi : ds.bhInsts[i]? = some bi) (him : ds.instMeta[i]? = some im)
    (hacc : im.bobAccepted = false) :
    bhDrvInstClean { ds with revealedSpks := bi.respSlot :: ds.revealedSpks } i = false := by
  simp [bhDrvInstClean, hbi, him, hacc]

theorem bhE2EDrvInstClean_postAccept_spkReveal {ℓ : ℕ} (σ : BHE2EDrvState S ℓ) (i : ℕ)
    (d : BHModelInst S ℓ) (im : ModelDriverInstanceMeta S)
    (u : Fin S.N_id) (j : Fin S.N_recv)
    (hd : σ.insts[i]? = some d) (him : σ.instMeta[i]? = some im)
    (hinit : (bhDrvSessionInitPrin? d.sid).isSome = true)
    (hik : im.ikACorrAtAccept = false)
    (hu : im.respPrin = some u) (hj : im.respSpkIdx = some j)
    (hacc : im.bobAccepted = true) :
    bhE2EDrvInstClean { σ with revealedSpks := (u, j) :: σ.revealedSpks } i = true := by
  simp [bhE2EDrvInstClean, hd, him, hinit, hik, hu, hj, hacc]

theorem bhE2EDrvInstClean_preAccept_spkReveal {ℓ : ℕ} (σ : BHE2EDrvState S ℓ) (i : ℕ)
    (d : BHModelInst S ℓ) (im : ModelDriverInstanceMeta S)
    (u : Fin S.N_id) (j : Fin S.N_recv)
    (hd : σ.insts[i]? = some d) (him : σ.instMeta[i]? = some im)
    (hu : im.respPrin = some u) (hj : im.respSpkIdx = some j)
    (hacc : im.bobAccepted = false) :
    bhE2EDrvInstClean { σ with revealedSpks := (u, j) :: σ.revealedSpks } i = false := by
  simp [bhE2EDrvInstClean, hd, him, hu, hj, hacc]

/-! ## 2. Cross-instance OPK consumption (`DEV-C20`) -/

theorem bhOpkAvailable_false_of_promoted
    (ims : List (ModelDriverInstanceMeta S))
    (cons : List (Fin S.N_id × Fin S.N_recv × Fin S.N_opk))
    (u : Fin S.N_id) (j : Fin S.N_recv) (opkId : UInt32) (opkPk : SignalPqxdh.Bytes)
    (bnd : SignalPqxdh.PreKeyBundleInput) (hbnd : bnd.opkB? = some (opkId, opkPk)) :
    bhOpkAvailable
      ({ respPrin := some u, respSpkIdx := some j, instOpkId? := some opkId } :: ims)
      cons u j bnd = false := by
  simp [bhOpkAvailable, hbnd]

theorem bhOpkAvailable_false_of_consumed
    (ims : List (ModelDriverInstanceMeta S))
    (cons : List (Fin S.N_id × Fin S.N_recv × Fin S.N_opk))
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (opkId : UInt32) (opkPk : SignalPqxdh.Bytes)
    (bnd : SignalPqxdh.PreKeyBundleInput) (hbnd : bnd.opkB? = some (opkId, opkPk))
    (hId : o.val = opkId.toNat) :
    bhOpkAvailable ims ((u, j, o) :: cons) u j bnd = false := by
  simp [bhOpkAvailable, hbnd, hId]

theorem bhDrvKeyInd_acceptOPK_refused_of_promoted {ℓ : ℕ} (P : SignalPqxdh.Primitives)
    (useRo : Bool) (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (hdr : SignalPqxdh.HandshakeHdr)
    (ds : ModelDriverState S ℓ) (st : SignalPqxdh.KeyIndState S)
    (h : bhOpkRespPromoted ds.instMeta u j o = true) :
    ((bhDrvKeyInd S ℓ P useRo (.acceptOPK u j o hdr)).run ds).run st =
      (pure ((.noneResp, ds), st) : ProbComp _) := by
  simp [bhDrvKeyInd, h]

theorem bhE2EDrvImplWith_acceptOPK_refused_of_promoted {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : LibsignalSpqrV1.MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (hdr : SignalPqxdh.HandshakeHdr) (σ : BHE2EDrvState S ℓ)
    (h : bhOpkRespPromoted σ.instMeta u j o = true) :
    (bhE2EDrvImplWith P ki C K qep decT encT (.inr (.inl (.inl (.acceptOPK u j o hdr))))).run σ =
      (pure (.noneResp, σ) : ProbComp _) := by
  simp [bhE2EDrvImplWith, bhKiRefusedByInstMeta, h]

theorem bhDrvMirror_records_consumedOpk_acceptFresh {ℓ : ℕ} (ds : ModelDriverState S ℓ)
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (hdr : SignalPqxdh.HandshakeHdr) :
    (bhDrvMirror ds (.acceptOPK u j o hdr) .acceptFreshResp).consumedOpks =
      (u, j, o) :: ds.consumedOpks := rfl

theorem bhDrvMirror_records_consumedOpk_drKey {ℓ : ℕ} (ds : ModelDriverState S ℓ)
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (hdr : SignalPqxdh.HandshakeHdr)
    (dk : SignalPqxdh.DRKey) :
    (bhDrvMirror ds (.acceptOPK u j o hdr) (.drKeyResp dk)).consumedOpks =
      (u, j, o) :: ds.consumedOpks := rfl

theorem bhE2EMirror_records_consumedOpk_acceptFresh {ℓ : ℕ} (σ : BHE2EDrvState S ℓ)
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (hdr : SignalPqxdh.HandshakeHdr) :
    (bhE2EMirror σ (.acceptOPK u j o hdr) .acceptFreshResp).consumedOpks =
      (u, j, o) :: σ.consumedOpks := rfl

theorem bhE2EMirror_records_consumedOpk_drKey {ℓ : ℕ} (σ : BHE2EDrvState S ℓ)
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (hdr : SignalPqxdh.HandshakeHdr)
    (dk : SignalPqxdh.DRKey) :
    (bhE2EMirror σ (.acceptOPK u j o hdr) (.drKeyResp dk)).consumedOpks =
      (u, j, o) :: σ.consumedOpks := rfl

theorem cliDrvStartM_rejects_consumed_opk {l : Nat} (P : SignalPqxdh.Primitives)
    (runM : Inputs → ProbComp (Option Outcome))
    (W : PEParams) (mode : BHDrvMode S)
    (sid : SignalPqxdh.SessionId S) (ds : CliDriverState S l) (st0 : SignalPqxdh.KeyIndState S)
    (hdr : SignalPqxdh.HandshakeHdr) (bnd : SignalPqxdh.PreKeyBundleInput)
    (u_resp : Fin S.N_id) (j_resp : Fin S.N_recv)
    (dk : SignalPqxdh.DRKey) (st1 st : SignalPqxdh.KeyIndState S) (spkSk : SignalPqxdh.Bytes)
    (u_init : Fin S.N_id) (t_init : List.Vector (BitVec 8) 160)
    (initPrinEntry respPrinEntry : SignalPqxdh.PrincipalEntry)
    (respSpkEntry : SignalPqxdh.SpkBundleEntry)
    (opkId : UInt32) (oe : SignalPqxdh.OpkEntry)
    (hguard : bhDrvGuard ds.toModelDriverState sid = some (hdr, bnd, (u_resp, j_resp)))
    (htest : (SignalPqxdh.pqxdhKeyIndImpl false S P (.testSession sid)).run st0 =
      pure (.drKeyResp dk, st1))
    (hrev : (SignalPqxdh.pqxdhKeyIndImpl false S P (.revealSpkSk u_resp j_resp)).run st1 =
      pure (.spkSkResp spkSk, st))
    (htape : ds.initTapes.find? (fun (s, _, _, _) => s == sid) = some (sid, u_init, bnd, t_init))
    (hinit : st.principals.find? (fun (idx, _) => idx == u_init.val) =
      some (u_init.val, initPrinEntry))
    (hresp : st.principals.find? (fun (idx, _) => idx == u_resp.val) =
      some (u_resp.val, respPrinEntry))
    (hspk : st.spkBundles.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val)) =
      some ((u_resp.val, j_resp.val), respSpkEntry))
    (hopkId : hdr.opkId? = some opkId)
    (hopk : st.opkEntries.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val, opkId.toNat)) =
      some ((u_resp.val, j_resp.val, opkId.toNat), oe))
    (hcons : oe.consumed = true) :
    ((Dir.cliDrvStartM S l P runM W mode sid).run ds).run st0 =
      (($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) >>= fun _ => pure ((none, ds), st0)) := by
  simp only [Dir.cliDrvStartM, StateT.run_bind, StateT.run_get, StateT.run_pure, StateT.run_lift,
    MonadLiftT.monadLift, MonadLift.monadLift, liftM, pure_bind, bind_assoc,
    hguard, htest, hrev, htape, hinit, hresp, hspk, hopkId, hopk, hcons,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-! ## 3. Failed `testSession` in `compositionLocalStart` -/

theorem compositionLocalStart_testSession_fail_no_reveal {ℓ : ℕ}
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : LibsignalSpqrV1.MlKem) (bMode? : Option Bool)
    (σ : BHE2EDrvState S ℓ) (sid : SignalPqxdh.SessionId S)
    (hdr : SignalPqxdh.HandshakeHdr) (bnd : SignalPqxdh.PreKeyBundleInput)
    (u : Fin S.N_id) (j : Fin S.N_recv)
    (kr1 : SignalPqxdh.KeyIndResponse) (st1 : SignalPqxdh.KeyIndState S)
    (hguard : bhE2EGuard σ sid = some (hdr, bnd, (u, j)))
    (htest : (ki (.testSession sid)).run σ.st = pure (kr1, st1))
    (hnotDr : ∀ dk, kr1 ≠ .drKeyResp dk) :
    compositionLocalStart ki C K bMode? σ sid = pure (none, { σ with st := st1 }) := by
  dsimp only [compositionLocalStart]
  rw [hguard]; dsimp only; rw [htest, pure_bind]
  cases kr1 with
  | drKeyResp dk => exact False.elim (hnotDr dk rfl)
  | _ => rfl

end CryptoVerification.E2E.Guards.MultiSessionDriverBugs
