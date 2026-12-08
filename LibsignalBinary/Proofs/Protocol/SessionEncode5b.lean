/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# `SessionRecord::serialize` Relocation & Optional-Cost Helpers (`Protocol.SessionEncode5b`, `P060`)

Defines `optSessCost`, `sessionStructureOwn_reloc_split`, `rustVecVecU8Own_slice_split`,
`VecVecU8Open`, and `rustVecVecU8Own_to_open` for `P060` `SessionRecord::serialize` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionEncode5b

open Arm64
open AtomSep (
  SepProp Dfrac Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append
  sepExists sepExists_intro sepExists_elim sepExists_sepConj_left
  sepImp_intro sepImp_mp
  emp_sepConj sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  ProtoSessionData SessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp ofNat64_add_one_ne_zero
  RelocAt reloc_ptsTo reloc_pair reloc_congr
  reloc_vecU8 reloc_vecChain reloc_optChain reloc_optPendingPreKey reloc_optPendingKyber
)

@[expose] def optSessCost (f : ProtoSessionData → Nat) : Option ProtoSessionData → Nat
  | none => 0
  | some sd => f sd

/-! ## 1. `SessionStructureOwn` `8 + 336`-Byte Relocation Splitter -/

private def SessionTail320 (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (sd : ProtoSessionData) (q : BitVec 64) : SepProp :=
  RustVecU8Own block q dq sd.remoteIdentityPublic ∗
  RustVecU8Own block (q + 24#64) dq sd.rootKey ∗
  DefsLayout.VecProtoChainOwn block (q + 48#64) dq sd.receiverChains ∗
  RustVecU8Own block (q + 72#64) dq sd.aliceBaseKey ∗
  RustVecU8Own block (q + 96#64) dq sd.pqRatchetState ∗
  DefsLayout.OptProtoChainOwn block (q + 120#64) dq sd.senderChain ∗
  DefsLayout.OptPendingPreKeyOwn block (q + 224#64) dq sd.pendingPreKey ∗
  DefsLayout.OptPendingKyberOwn block (q + 272#64) dq sd.pendingKyberPreKey ∗
  ptsToU32 (q + 304#64) dq sd.sessionVersion ∗
  ptsToU32 (q + 308#64) dq sd.previousCounter ∗
  ptsToU32 (q + 312#64) dq sd.remoteRegistrationId ∗
  ptsToU32 (q + 316#64) dq sd.localRegistrationId

private theorem reloc_sessionTail320 (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (sd : ProtoSessionData) : RelocAt (SessionTail320 block dq sd) dq 320 := by
  have hl32 : ∀ w, (leBytes32 w).length = 4 := fun _ => by simp
  have h1 := reloc_pair (reloc_vecU8 block dq sd.remoteIdentityPublic)
    (reloc_vecU8 block dq sd.rootKey)
  have h2 := reloc_pair (reloc_pair (reloc_pair h1 (reloc_vecChain block dq sd.receiverChains))
    (reloc_vecU8 block dq sd.aliceBaseKey)) (reloc_vecU8 block dq sd.pqRatchetState)
  have h3 := reloc_pair (reloc_pair (reloc_pair h2 (reloc_optChain block dq sd.senderChain))
    (reloc_optPendingPreKey block dq sd.pendingPreKey))
    (reloc_optPendingKyber block dq sd.pendingKyberPreKey)
  have h4 := reloc_pair (reloc_pair (reloc_pair (reloc_pair h3
    (reloc_ptsTo dq (leBytes32 sd.sessionVersion)))
    (reloc_ptsTo dq (leBytes32 sd.previousCounter)))
    (reloc_ptsTo dq (leBytes32 sd.remoteRegistrationId)))
    (reloc_ptsTo dq (leBytes32 sd.localRegistrationId))
  refine reloc_congr (fun q => ?_) h4
  dsimp only [SessionTail320]
  simp only [hl32, Nat.reduceAdd, sepConj_assoc]
  rfl

/-- Splits `SessionStructureOwn block src .full sd` into its leading `u64` (`w0`, satisfying
`(w0 + 1#64 == 0#64) = false`) plus `336` trailing bytes `tail336`, with a magic wand relocating
`sd` to `dst`. -/
theorem sessionStructureOwn_reloc_split (block : BitVec 64 → Nat → SepProp)
    (src dst : BitVec 64) (sd : ProtoSessionData) (hdst : dst.toNat + 344 ≤ 2 ^ 64) :
    SessionStructureOwn block src .full sd ⊢
      ∃ₛ w0 : BitVec 64, ∃ₛ tail336 : List (BitVec 8),
        ⌜(w0 + 1#64 == 0#64) = false ∧ tail336.length = 336⌝ ∗
        ptsToU64 src .full w0 ∗
        ptsTo (src + 8#64) .full tail336 ∗
        ((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full tail336) -∗
          SessionStructureOwn block dst .full sd) := by
  have hss_eq : ∀ p : BitVec 64,
      SessionStructureOwn block p .full sd =
      (⌜p.toNat + 344 ≤ 2 ^ 64⌝ ∗
       RustVecU8Own block p .full sd.localIdentityPublic ∗
       SessionTail320 block .full sd (p + 24#64)) := by
    intro p
    dsimp only [SessionStructureOwn, SessionTail320]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hss_eq src, hss_eq dst]
  refine pure_sepConj_elim_left fun _ => ?_
  dsimp only [RustVecU8Own]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun locCap => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun locBuf => ?_
  refine (Entails.of_eq (by sep_perm :
    ((⌜src.toNat + 24 ≤ 2 ^ 64 ∧ sd.localIdentityPublic.length ≤ locCap ∧ locCap < 2 ^ 63 ∧
       locBuf ≠ 0#64 ∧ locBuf.toNat + locCap ≤ 2 ^ 64⌝ ∗ _) ∗ _) =
    ⌜src.toNat + 24 ≤ 2 ^ 64 ∧ sd.localIdentityPublic.length ≤ locCap ∧ locCap < 2 ^ 63 ∧
      locBuf ≠ 0#64 ∧ locBuf.toNat + locCap ≤ 2 ^ 64⌝ ∗ _)).trans <|
    pure_sepConj_elim_left fun ⟨_, hlocLe, hloc63, hlocNe, hlocBnd⟩ => ?_
  let Hloc : SepProp :=
    if locCap = 0 then emp
    else ptsTo locBuf .full sd.localIdentityPublic ∗
      ptsToUninit (locBuf + BitVec.ofNat 64 sd.localIdentityPublic.length)
        (locCap - sd.localIdentityPublic.length) ∗
      block locBuf locCap
  have hdst320 : (dst + 24#64).toNat + 320 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hrel320 := reloc_sessionTail320 block .full sd (src + 24#64) (dst + 24#64) hdst320
  let hdr16 := leBytes64 locBuf ++ leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)
  have hhdr16_src :
      (ptsToU64 (src + 8#64) .full locBuf ∗
       ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length)) =
      ptsTo (src + 8#64) .full hdr16 := by
    have h := ptsTo_append (addr := src + 8#64) (dq := .full)
      (bs1 := leBytes64 locBuf)
      (bs2 := leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) (by simp)
    rw [show (leBytes64 locBuf).length = 8 by simp,
        show (src + 8#64) + 8#64 = src + 16#64 by bv_omega] at h
    exact h.symm
  have hhdr16_dst :
      ptsTo (dst + 8#64) .full hdr16 =
      (ptsToU64 (dst + 8#64) .full locBuf ∗
       ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length)) := by
    have h := ptsTo_append (addr := dst + 8#64) (dq := .full)
      (bs1 := leBytes64 locBuf)
      (bs2 := leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) (by simp)
    rw [show (leBytes64 locBuf).length = 8 by simp,
        show (dst + 8#64) + 8#64 = dst + 16#64 by bv_omega] at h
    exact h
  simp only [↓reduceIte]
  refine (Entails.of_eq (by dsimp only [Hloc]; sep_perm :
    _ = SessionTail320 block .full sd (src + 24#64) ∗
      (ptsToU64 src .full (BitVec.ofNat 64 locCap) ∗
       (ptsToU64 (src + 8#64) .full locBuf ∗
        ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
       Hloc))).trans ?_
  refine Entails.trans (sepConj_mono_left _ hrel320) ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun raw320 => ?_
  refine (Entails.of_eq (by sep_perm :
    ((⌜raw320.length = 320⌝ ∗ ptsTo (src + 24#64) .full raw320 ∗
      (ptsTo (dst + 24#64) .full raw320 -∗ SessionTail320 block .full sd (dst + 24#64))) ∗ _) =
    ⌜raw320.length = 320⌝ ∗
    (ptsToU64 src .full (BitVec.ofNat 64 locCap) ∗
     (ptsToU64 (src + 8#64) .full locBuf ∗
      ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
     ptsTo (src + 24#64) .full raw320 ∗ Hloc ∗
     (ptsTo (dst + 24#64) .full raw320 -∗ SessionTail320 block .full sd (dst + 24#64))))).trans <|
    pure_sepConj_elim_left fun hraw320 => ?_
  rw [hhdr16_src]
  have hm_src :
      (ptsTo (src + 8#64) .full hdr16 ∗ ptsTo (src + 24#64) .full raw320) =
      ptsTo (src + 8#64) .full (hdr16 ++ raw320) := by
    have h := ptsTo_append (addr := src + 8#64) (dq := .full) (bs1 := hdr16) (bs2 := raw320)
      (by simp [hdr16, hraw320])
    rw [show hdr16.length = 16 by simp [hdr16],
        show (src + 8#64) + 16#64 = src + 24#64 by bv_omega] at h
    exact h.symm
  have hm_dst :
      ptsTo (dst + 8#64) .full (hdr16 ++ raw320) =
      (ptsTo (dst + 8#64) .full hdr16 ∗ ptsTo (dst + 24#64) .full raw320) := by
    have h := ptsTo_append (addr := dst + 8#64) (dq := .full) (bs1 := hdr16) (bs2 := raw320)
      (by simp [hdr16, hraw320])
    rw [show hdr16.length = 16 by simp [hdr16],
        show (dst + 8#64) + 16#64 = dst + 24#64 by bv_omega] at h
    exact h
  refine Entails.trans ?_ (sepExists_intro (fun w => ∃ₛ t, _) (BitVec.ofNat 64 locCap))
  refine Entails.trans ?_ (sepExists_intro _ (hdr16 ++ raw320))
  have hw0_ne := ofNat64_add_one_ne_zero hloc63
  have hlen336 : (hdr16 ++ raw320).length = 336 := by simp [hdr16, hraw320]
  refine pure_sepConj_intro_left ⟨hw0_ne, hlen336⟩ ?_
  rw [← sepConj_assoc (ptsTo (src + 8#64) .full hdr16), hm_src]
  refine (Entails.of_eq (by sep_perm :
    (ptsToU64 src .full (BitVec.ofNat 64 locCap) ∗ ptsTo (src + 8#64) .full (hdr16 ++ raw320) ∗
      Hloc ∗ (ptsTo (dst + 24#64) .full raw320 -∗ SessionTail320 block .full sd (dst + 24#64))) =
    ptsToU64 src .full (BitVec.ofNat 64 locCap) ∗ ptsTo (src + 8#64) .full (hdr16 ++ raw320) ∗
      (Hloc ∗ (ptsTo (dst + 24#64) .full raw320 -∗ SessionTail320 block .full sd (dst + 24#64))))).trans ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
  rw [hm_dst, hhdr16_dst]
  rw [pure_eq_emp hdst, emp_sepConj]
  have hpackLoc :
      (ptsToU64 dst .full (BitVec.ofNat 64 locCap) ∗
       ptsToU64 (dst + 8#64) .full locBuf ∗
       ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗ Hloc) ⊢
      (∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜dst.toNat + 24 ≤ 2 ^ 64 ∧ sd.localIdentityPublic.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (dst + 8#64) .full bufPtr ∗
        ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        (if cap = 0 then emp
         else ptsTo bufPtr .full sd.localIdentityPublic ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 sd.localIdentityPublic.length)
             (cap - sd.localIdentityPublic.length) ∗ block bufPtr cap)) := by
    refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) locCap)
    refine Entails.trans ?_ (sepExists_intro _ locBuf)
    exact pure_sepConj_intro_left ⟨by omega, hlocLe, hloc63, hlocNe, hlocBnd⟩ (by dsimp [Hloc]; sep_perm)
  refine (Entails.of_eq (by sep_perm :
    ((Hloc ∗ (ptsTo (dst + 24#64) .full raw320 -∗ SessionTail320 block .full sd (dst + 24#64))) ∗
     (ptsToU64 dst .full (BitVec.ofNat 64 locCap) ∗
      ((ptsToU64 (dst + 8#64) .full locBuf ∗
        ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
       ptsTo (dst + 24#64) .full raw320))) =
    (ptsToU64 dst .full (BitVec.ofNat 64 locCap) ∗
     ptsToU64 (dst + 8#64) .full locBuf ∗
     ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗ Hloc) ∗
    ((ptsTo (dst + 24#64) .full raw320 -∗ SessionTail320 block .full sd (dst + 24#64)) ∗
     ptsTo (dst + 24#64) .full raw320))).trans ?_
  exact Entails.trans (sepConj_mono_left _ hpackLoc) (sepConj_mono_right _ (sepImp_mp _ _))

/-! ## 2. Opened `Vec<Vec<u8>>` Ownership & Slice Split Helpers -/

theorem rustVecVecU8Own_slice_split (block : BitVec 64 → Nat → SepProp)
    (sBuf : BitVec 64) (dq : Dfrac) (sCap : Nat) (prev : List (List (BitVec 8)))
    (hle : prev.length ≤ sCap) :
    (if sCap = 0 then emp
     else RustVecU8SliceOwn block sBuf dq prev ∗
       if dq = .full then
         ptsToUninit (sBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (sCap - prev.length)) ∗
         block sBuf (24 * sCap)
       else emp) =
    (RustVecU8SliceOwn block sBuf dq prev ∗
     (if sCap = 0 then emp
      else if dq = .full then
        ptsToUninit (sBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (sCap - prev.length)) ∗
        block sBuf (24 * sCap)
      else emp)) := by
  by_cases hs0 : sCap = 0
  · subst hs0
    have hp : prev = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hp; simp [RustVecU8SliceOwn]
  · simp [hs0]

/-- Non-slice header/tail portion of `VecVecU8Open`. -/
@[expose] def VecVecU8OpenRest (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (cap : Nat) (prev : List (List (BitVec 8))) : SepProp :=
  ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ prev.length ≤ cap ∧ cap < 2 ^ 63 ∧ 24 * cap < 2 ^ 63 ∧
    bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 24 * cap ≤ 2 ^ 64⌝ ∗
  ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
  ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
  ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 prev.length) ∗
  (if cap = 0 then emp
   else ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * prev.length)) (24 * (cap - prev.length)) ∗
     block bufPtr (24 * cap))

/-- Opened `RustVecVecU8Own block hdrPtr .full prev` exposing `(cap, bufPtr)`. -/
@[expose] def VecVecU8Open (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (cap : Nat) (prev : List (List (BitVec 8))) : SepProp :=
  RustVecU8SliceOwn block bufPtr .full prev ∗ VecVecU8OpenRest block hdrPtr bufPtr cap prev

theorem rustVecVecU8Own_to_open (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (prev : List (List (BitVec 8))) :
    RustVecVecU8Own block hdrPtr .full prev ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64, VecVecU8Open block hdrPtr bufPtr cap prev := by
  dsimp only [RustVecVecU8Own, VecVecU8Open, VecVecU8OpenRest]
  refine sepExists_elim fun cap => sepExists_elim fun bufPtr =>
    pure_sepConj_elim_left fun hbnd => ?_
  refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  by_cases hc0 : cap = 0
  · subst hc0
    have hp : prev = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hp
    simp only [↓reduceIte, RustVecU8SliceOwn]
    exact Entails.trans (pure_sepConj_intro_left hbnd Entails.rfl) (by sep_perm)
  · simp only [hc0, ↓reduceIte]
    exact Entails.trans (pure_sepConj_intro_left hbnd Entails.rfl) (by sep_perm)

end LibsignalBinary.Proofs.Protocol.SessionEncode5b
