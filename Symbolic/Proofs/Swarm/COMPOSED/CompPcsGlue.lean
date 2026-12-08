/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.COMPOSED.CompPcsClosed -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.COMPOSED.CompPcsEngine -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.COMPOSED.CompTightClosed -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.Bytes.AttackerKnowledge
import DY.ALaCarte.Basic
import DY.Trace.Basic
import DY.Trace.BaseAttackerKnowledge
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import DY.EquationalTheory.KdfExtract
import Symbolic.Specifications.Model.EquationalTheory.SymEnc
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import Symbolic.Specifications.Model.EquationalTheory.X25519
import Symbolic.Specifications.Model.EquationalTheory.Kem
import Symbolic.Specifications.Model.EquationalTheory.Spqr
import Symbolic.Proofs.Swarm.COMPOSED.CompDhsOrigin
import DyLeanLemmas.DY.Bytes.Basic

/-!
# Composed PCS Witness Closure and Engine Bridges

Defines the witness-based exposure set `CompPcsWitnessExposure` and tight closure
`CompTightClosedW` as instantiations of `StructuredExposure` and `TightClosed`, proves honest
DH-share compromise inversion under witness exposure, and instantiates
`CompPcsEngine.PcsKdfClosureInv` and `CompPcsEngine.PcsWitnessClosureInv` for `CompTrClosed`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.COMPOSED.CompRatchet

open DY DY.Comparse
open DY.Literal DY.Concat DY.DiffieHellman DY.KdfExtract DY.SymEnc DY.Trunc
open DY.X25519 DY.PQKem DY.Signature DY.Spqr DY.TrWire
open DY.Libsignal.TripleRatchet (SessionInfo createChain kdfCk)
open DY.Libsignal.PQXDH (PQXDHEvent pqxdhKdf)
open DY.Libsignal.TripleRatchet (TREvent TRSignalMsg parseTrSignalMsg)
open DY.Libsignal.TripleRatchet.Cheval (StateStoredAt)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Security
open Symbolic.Swarm.COMPOSED

/-! ## `MsgEncWitnessAt` and Honest DH-Share Compromise Inversion -/

/-- Monotone witness that `r` was stored as SPQR send coins in a `TRState` or sent as a
`SymEnc.symEnc` plaintext inside a `TrWireMsg` on `tr` (`messageEncrypt`). -/
@[expose] def MsgEncWitnessAt (tr : ExecTrace) (r : Bytes) : Prop :=
  (∃ me st idx s, StateStoredAt me st idx tr ∧ st.spqr = (Spqr.spqrSend s r).1) ∨
  (∃ v rk c pc k iv pq ev mac, tr.BaseAttackerKnows (Concat.concat
      (TrWire.trWireMsg v rk c pc (SymEnc.symEnc k iv r) pq ev) mac))

theorem MsgEncWitnessAt.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {r : Bytes}
    (h : MsgEncWitnessAt tr r) : MsgEncWitnessAt tr' r := by
  rcases h with ⟨me, st, idx, s, hst, hspqr⟩ | ⟨v, rk, c, pc, k, iv, pq, ev, mac, hbase⟩
  · exact .inl ⟨me, st, idx, s, CompTrace.trStateStoredAt_mono hle hst, hspqr⟩
  · exact .inr ⟨v, rk, c, pc, k, iv, pq, ev, mac, baseAttackerKnows_mono hle hbase⟩

theorem msgEncWitnessAt_implies_compPcsClosed {tr : ExecTrace} (hInv : CompDhsOriginInv tr)
    {r : Bytes} (hw : MsgEncWitnessAt tr r) : CompPcsClosed tr r := by
  rcases hw with ⟨me, st, idx, s, hst, hspqr⟩ | ⟨v, rk, c, pc, k, iv, pq, ev, mac, hbase⟩
  · have hspqr_c : CompPcsClosed tr st.spqr := (hInv.trSt_ok me st idx hst).2.2.2.2
    rw [hspqr] at hspqr_c; exact (CompPcsClosed.inv_spqrSendState hspqr_c).2
  · exact CompPcsClosed.inv_symEnc (CompPcsClosed.inv_trWireMsg (CompPcsClosed.inv_concat (hInv.base_ok _ hbase)).1).2.1

theorem honestDH_implies_isCompDhsOf {tr : ExecTrace} {d : Bytes}
    (hdh : CompPcsEngine.IsHonestDH tr d) : ∃ s rIdx, IsCompDhsOf tr d s rIdx := by
  rcases hdh with ⟨s, i, hev⟩ | ⟨me, st, idx, hst, hdhs⟩
  · exact ⟨s, i + 2, .inr (.inl ⟨i, hev, rfl⟩)⟩
  · exact ⟨st.sessionInfo me, st.rIdx, .inl ⟨st, idx, hst, rfl, hdhs, rfl⟩⟩

theorem honestDH_rand_of_reachable {tr : ExecTrace} (hreach : tr.Reachable DY.Libsignal.Composed.reachability)
    (d : Bytes) (hdh : CompPcsEngine.IsHonestDH tr d) : ∃ ts, d = mkRand ts 32 := by
  obtain ⟨s, rIdx, hdhs⟩ := honestDH_implies_isCompDhsOf hdh
  obtain ⟨t, _, hdhs_eq⟩ := (compDhsOriginInv_reachable hreach).dhs_rand d s rIdx hdhs
  exact ⟨t, hdhs_eq⟩

theorem exposedDHs_rand_of_reachable {tr : ExecTrace} (hreach : tr.Reachable DY.Libsignal.Composed.reachability)
    (s : SessionInfo) (d : Bytes) (i : Nat)
    (hev : tr.EventLogged (TREvent.ExposedDHs s d i)) : ∃ ts, d = mkRand ts 32 := by
  obtain ⟨t, _, hdhs_eq⟩ := (compDhsOriginInv_reachable hreach).dhs_rand d s i (.inr (.inr hev))
  exact ⟨t, hdhs_eq⟩

/-- On any reachable composed trace, if `IsCompDhsOf tr dhs s rIdx` holds and `dhs` satisfies
`dhs.AttackerKnows tr ∨ MsgEncWitnessAt tr dhs`, then `TREvent.ExposedDHs s dhs rIdx` or
`PQXDHEvent.BrokenDH` was logged on `tr`. -/
theorem dhs_exposed_or_brokenDH_of_knows_or_witness {tr : ExecTrace}
    (hreach : tr.Reachable DY.Libsignal.Composed.reachability)
    {s : SessionInfo} {dhs : Bytes} {rIdx : Nat} (hdhs : IsCompDhsOf tr dhs s rIdx)
    (hk : dhs.AttackerKnows tr ∨ MsgEncWitnessAt tr dhs) :
    tr.EventLogged (TREvent.ExposedDHs s dhs rIdx) ∨ tr.EventLogged PQXDHEvent.BrokenDH := by
  have hInv := compDhsOriginInv_reachable hreach
  obtain ⟨t, _, rfl⟩ := hInv.dhs_rand dhs s rIdx hdhs
  have hclosed : CompPcsClosed tr (mkRand t 32) :=
    hk.elim (CompPcsClosed.of_attackerKnows hInv.base_ok) (msgEncWitnessAt_implies_compPcsClosed hInv)
  rcases CompPcsClosed.inv_rnd hclosed with ⟨_, hnot | ⟨s', r', hexp⟩ | hbrk⟩ | hbrk
  · exact False.elim (hnot s rIdx hdhs)
  · obtain ⟨rfl, rfl⟩ := hInv.dhs_unique _ s' r' s rIdx (.inr (.inr hexp)) hdhs; exact .inl hexp
  · exact .inr hbrk
  · exact .inr hbrk

/-- On any reachable composed trace, if `CompPcsEngine.IsHonestDH tr d` holds and `d` satisfies
`d.AttackerKnows tr ∨ MsgEncWitnessAt tr d`, then `ExposedDHs` or `BrokenDH` was logged. -/
theorem honestDH_exposed_or_brokenDH_of_knows_or_witness {tr : ExecTrace}
    (hreach : tr.Reachable DY.Libsignal.Composed.reachability)
    {d : Bytes} (hdh : CompPcsEngine.IsHonestDH tr d) (hk : d.AttackerKnows tr ∨ MsgEncWitnessAt tr d) :
    (∃ s i, tr.EventLogged (TREvent.ExposedDHs s d i)) ∨ tr.EventLogged PQXDHEvent.BrokenDH := by
  obtain ⟨s, rIdx, hdhs⟩ := honestDH_implies_isCompDhsOf hdh
  exact (dhs_exposed_or_brokenDH_of_knows_or_witness hreach hdhs hk).imp (fun hexp => ⟨s, rIdx, hexp⟩) id

/-! ## `CompPcsWitnessExposure` and `CompTightClosedW` -/

/-- Witness-based structured exposure set replacing `MsgEncRandAt` with `MsgEncWitnessAt`. -/
abbrev CompPcsWitnessExposure : ExecTrace → Bytes → Prop := StructuredExposure MsgEncWitnessAt

theorem isAtomic_compPcsWitnessExposure (tr : ExecTrace) : IsAtomicExposure (CompPcsWitnessExposure tr) :=
  isAtomic_structuredExposure MsgEncWitnessAt tr

theorem CompPcsWitnessExposure.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {b : Bytes}
    (h : CompPcsWitnessExposure tr b) : CompPcsWitnessExposure tr' b :=
  StructuredExposure.mono MsgEncWitnessAt.mono hle h

theorem CompPcsWitnessExposure.exists_mkRand_or_kdfExtract {tr : ExecTrace} {b : Bytes}
    (h : CompPcsWitnessExposure tr b) :
    (∃ ts sz, b = mkRand ts sz) ∨ (∃ s m, b = kdfExtract s m) :=
  StructuredExposure.exists_mkRand_or_kdfExtract h

/-- On any reachable trace `tr`, `CompPcsWitnessExposure tr` embeds into
`CompPcsEngine.CompPcsWitnessExposureFor (MsgEncWitnessAt tr) tr` using `CompDhsOriginInv`. -/
theorem CompPcsWitnessExposure.to_engineExposure {tr : ExecTrace}
    (hreach : tr.Reachable DY.Libsignal.Composed.reachability) {b : Bytes} (hexp : CompPcsWitnessExposure tr b) :
    CompPcsEngine.CompPcsWitnessExposureFor (MsgEncWitnessAt tr) tr b := by
  cases hexp with
  | rand hr => exact .rand hr (fun hhon => honestDH_exposed_or_brokenDH_of_knows_or_witness hreach hhon hr)
  | pqr => exact .pqr
  | exposedRK hrk hev => exact .exposedRK hrk hev
  | exposedCKs hsk hev => exact .exposedCKs hsk hev
  | exposedCKr hsk hev => exact .exposedCKr hsk hev
  | exposedMK hm hev => exact .exposedMK hm hev

/-- Tight witness-exposure closure with invertible `dhPk` and `kemPk` constructors for
`invertDH` / `invertKEM` preservation across all 23 composed transitions. -/
abbrev CompTightClosedW (tr : ExecTrace) : Bytes → Prop := TightClosed (CompPcsWitnessExposure tr)

theorem CompTightClosedW.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {b : Bytes}
    (h : CompTightClosedW tr b) : CompTightClosedW tr' b :=
  TightClosed.mono_pred (fun _ => CompPcsWitnessExposure.mono hle) h

/-! ## `CompTrClosed` Closure Interface Instances -/

section DhPackWitnessInversion
unseal Bytes

theorem not_witnessExposureFor_dh_pack {MsgEncWitness : Bytes → Prop} {tr : ExecTrace}
    (hdhs : ∀ d, CompPcsEngine.IsHonestDH tr d → ∃ ts, d = mkRand ts 32)
    (hexpDH : ∀ s d i, tr.EventLogged (TREvent.ExposedDHs s d i) → ∃ ts, d = mkRand ts 32) (sk pk : Bytes) :
    ¬ CompPcsEngine.CompPcsWitnessExposureFor MsgEncWitness tr
        (({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes).pack) := by
  intro hexp
  generalize hq : (({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes).pack) = q at hexp
  cases hexp with
  | rand _ _ => exact DY.BytesView.pack_ne_pack_of_proj_none hq
  | exposedDHs hev => obtain ⟨_, hts⟩ := hexpDH _ _ _ hev; rw [hts] at hq; exact DY.BytesView.pack_ne_pack_of_proj_none hq
  | brokenDH hhon _ => obtain ⟨_, hts⟩ := hdhs _ hhon; rw [hts] at hq; exact DY.BytesView.pack_ne_pack_of_proj_none hq
  | pqr => change _ = kdfExtract _ _ at hq; dsimp [kdfExtract] at hq; exact DY.BytesView.pack_ne_pack_of_proj_none hq
  | exposedRK hrk _ => obtain ⟨_, _, _, rfl⟩ := hrk; change _ = kdfExtract _ _ at hq; dsimp [kdfExtract] at hq; exact DY.BytesView.pack_ne_pack_of_proj_none hq
  | exposedCKs hsk _ | exposedCKr hsk _ =>
    obtain ⟨_, _, rfl⟩ := IsScheduleKey.exists_kdfExtract hsk; dsimp [kdfExtract] at hq
    exact DY.BytesView.pack_ne_pack_of_proj_none hq
  | exposedMK hm _ => obtain ⟨_, rfl⟩ := hm; change _ = kdfExtract _ _ at hq; dsimp [kdfExtract] at hq; exact DY.BytesView.pack_ne_pack_of_proj_none hq

end DhPackWitnessInversion

theorem pcsKdfClosureInv_compTrClosed (E : Bytes → Prop) : CompPcsEngine.PcsKdfClosureInv E (CompTrClosed E) where
  inv_trKeyKnown hc hp _ _ h := CompTrClosed.inv_trKeyKnown hc hp h
  inv_kdfCk_snd_chainKeyAt h := CompTrClosed.inv_kdfCk_snd_chainKeyAt h
  inv_kdfExtract_salt h := CompTrClosed.inv_kdfExtract_salt h

theorem pcsWitnessClosureInv_compTrClosed {EW : Bytes → Prop}
    (hEW : ∀ sk pk, ¬ EW (({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes).pack)) :
    CompPcsEngine.PcsWitnessClosureInv EW (CompTrClosed EW) where
  inv_trKeyKnown hc hp _ _ h := CompTrClosed.inv_trKeyKnown hc hp h
  inv_kdfCk_snd_chainKeyAt h := CompTrClosed.inv_kdfCk_snd_chainKeyAt h
  inv_kdfExtract h := CompTrClosed.inv_kdfExtract h
  inv_dh_dhPk _ _ h := CompTrClosed.inv_dh_dhPk_of_nonDh hEW h
  inv_mkRand h := CompTrClosed.inv_rnd h

end Symbolic.Swarm.COMPOSED.CompRatchet
