/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode5a -- proof-setup: allow-public-import

/-!
# `SessionRecord::serialize` Clone & `336`-Byte Relocation Prologue (`Protocol.SessionEncode5b`, `P060`)

Proves `sessionStructureOwn_reloc_split` and the `curr`/`prev` clone + `336`-byte `memcpy`
relocation prologue (`+0x020..+0x084`) of `P060` `SessionRecord::serialize` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionEncode5b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails AbiCallOk MachineRegs Reaches
  CalleeSavedPreserved StackBelow CodeAtomLoaded
  regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add
  sepExists sepExists_intro sepExists_elim sepExists_sepConj_left
  sepImp_intro sepImp_mp
  emp_sepConj sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  vecVecU8ClonePhysCost vecVecU8CloneSlotsCost vec_vec_u8_clone_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp SimdCsEq simdCsEq_upd simdCsEq_step memcpy_in_rt
  ofNat64_add_one_ne_zero
  RelocAt reloc_ptsTo reloc_pair reloc_congr
  reloc_vecU8 reloc_vecChain reloc_optChain reloc_optPendingPreKey reloc_optPendingKyber
)
open LibsignalBinary.Proofs.Protocol.SessionClone (
  sessionStructureCloneAtom sessionStructureCloneCostSpec
  sessionStructureCloneCostSpec_frameX16 sessionStructureCloneCostSpec_frameX30
  session_structure_clone_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionEncode5a (
  sessionRecordSerializeAtom
  SessionRecordSerializeBounded optSessionClonePhysCost optSessionCloneSlotsCost
)

attribute [local simp] sessionStructureCloneCostSpec_frameX16 sessionStructureCloneCostSpec_frameX30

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
  refine pure_sepConj_elim_left fun hsrc344 => ?_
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

private theorem rustVecVecU8Own_slice_split (block : BitVec 64 → Nat → SepProp)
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

/-! ## 2. Stage 1: `curr` + `prev` Clone & `336`-Byte `memcpy` Relocation (`+0x020..+0x084`) -/

set_option maxHeartbeats 350000 in
theorem sr_clone_prologue_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ssPhys ssSlots : ProtoSessionData → Nat)
    (pa0 sa0 stRem : Nat) (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionRecordSerializeAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spF sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hssClone : ∀ (sretPtr srcPtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr sessionStructureCloneAtom.id) ctx
        (sessionStructureCloneCostSpec m.Heap m.Block m.Block ssPhys ssSlots
          sretPtr srcPtr dqRec sd pa sa m.mallocStackNeed))
    (hbnd : SessionRecordSerializeBounded prev curr)
    (hpa : optSessCost ssPhys curr + vecVecU8ClonePhysCost prev ≤ pa0)
    (hsa : optSessCost ssSlots curr + vecVecU8CloneSlotsCost prev ≤ sa0)
    (hsp_bnd : spF.toNat + 704 ≤ 2 ^ 64)
    (hsp_al : spF.toNat % 16 = 0)
    (hst : 656 + m.mallocStackNeed ≤ stRem)
    (rb0 rb : MachineRegs) (Frame : SepProp) (finalPost : BitVec 64 → SepProp)
    (hsp : rb.sp = spF) (h29 : rb.x29 = spF + 0x2c0#64)
    (h0 : rb.x0 = recPtr) (h8 : rb.x8 = sretPtr) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ (rbN : MachineRegs) (x23v : BitVec 64),
      rbN.sp = spF → rbN.x29 = spF + 0x2c0#64 →
      rbN.x19 = sretPtr → rbN.x23 = x23v → rbN.x24 = spF →
      (x23v + 1#64 == 0#64) = curr.isNone →
      SimdCsEq rb0 rbN →
      Reaches onExit (pl.atomAddr sessionRecordSerializeAtom.id + 0x084#64)
        (ctx ∗ regsOwn rbN ∗ StackBelow spF stRem ∗
         RustVecVecU8Own m.Block spF .full prev ∗
         OptSessionStructureOwn m.Block (spF + 0x18#64) .full curr ∗
         ptsToUninit (spF + 0x170#64) 336 ∗
         SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
         m.Heap (pa0 - optSessCost ssPhys curr - vecVecU8ClonePhysCost prev)
           (sa0 - optSessCost ssSlots curr - vecVecU8CloneSlotsCost prev) ∗
         Frame) finalPost) :
    Reaches onExit (pl.atomAddr sessionRecordSerializeAtom.id + 0x020#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF stRem ∗
       ptsToUninit spF 704 ∗
       SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
       m.Heap pa0 sa0 ∗ Frame) finalPost := by
  have hv_sc := hpl.no_veneers sessionRecordSerializeAtom.id 0x040
  have hv_m1 := hpl.no_veneers sessionRecordSerializeAtom.id 0x054
  have hv_vc := hpl.no_veneers sessionRecordSerializeAtom.id 0x06c
  have hv_m2 := hpl.no_veneers sessionRecordSerializeAtom.id 0x080
  have hsp_cur : rb.sp.toNat % 16 = 0 := hsp ▸ hsp_al
  obtain ⟨h24Max, hallMax, hcurrBnd, _⟩ := hbnd
  -- Split `ptsToUninit spF 704` into `368 + 336`
  rw [ptsToUninit_add (addr := spF) (m := 368) (n := 336) (by omega)]
  conv => arg 3; dsimp only [SessionRecordRawOwn]
  refine Reaches.mono_pre
    (P' := ⌜recPtr.toNat + 368 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow spF stRem ∗
       ptsToUninit spF 368 ∗ ptsToUninit (spF + 0x170#64) 336 ∗
       RustVecVecU8Own m.Block recPtr dqRec prev ∗
       OptSessionStructureOwn m.Block (recPtr + 0x18#64) dqRec curr ∗
       m.Heap pa0 sa0 ∗ Frame))
    (by sep_perm) (Reaches.pure_left fun hrec368 => ?_)
  -- Join point at `+0x060` after `curr` clone / niche load
  suffices hk60 : ∀ (rb1 : MachineRegs) (w0 : BitVec 64) (tail336 : List (BitVec 8)),
      rb1.sp = spF → rb1.x29 = spF + 0x2c0#64 →
      rb1.x19 = sretPtr → rb1.x20 = recPtr → rb1.x23 = w0 →
      (w0 + 1#64 == 0#64) = curr.isNone → tail336.length = 336 →
      SimdCsEq rb0 rb1 →
      Reaches onExit (pl.atomAddr sessionRecordSerializeAtom.id + 0x060#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow spF stRem ∗
         ptsToUninit spF 24 ∗ ptsToUninit (spF + 0x18#64) 8 ∗ ptsToUninit (spF + 0x20#64) 336 ∗
         ptsTo (spF + 0x170#64) .full tail336 ∗
         ((ptsToU64 (spF + 0x18#64) .full w0 ∗ ptsTo (spF + 0x20#64) .full tail336) -∗
           OptSessionStructureOwn m.Block (spF + 0x18#64) .full curr) ∗
         RustVecVecU8Own m.Block recPtr dqRec prev ∗
         OptSessionStructureOwn m.Block (recPtr + 0x18#64) dqRec curr ∗
         m.Heap (pa0 - optSessCost ssPhys curr) (sa0 - optSessCost ssSlots curr) ∗
         Frame) finalPost by
    have hrb : rb = { rb with sp := spF, x29 := spF + 0x2c0#64, x0 := recPtr, x8 := sretPtr } := by
      cases rb; dsimp only at *; rw [hsp, h29, h0, h8]
    cases curr with
    | none =>
      dsimp only [OptSessionStructureOwn, optSessCost, Nat.sub_zero] at hk60 ⊢
      refine Reaches.mono_pre
        (P' := (∃ₛ srcTail : List (BitVec 8),
          ⌜(recPtr + 24#64).toNat + 344 ≤ 2 ^ 64 ∧ srcTail.length = 336⌝ ∗
          ptsToU64 (recPtr + 24#64) dqRec vecNoneNicheWord ∗
          ptsTo ((recPtr + 24#64) + 8#64) dqRec srcTail) ∗
          (ctx ∗ regsOwn rb ∗ StackBelow spF stRem ∗
           ptsToUninit spF 368 ∗ ptsToUninit (spF + 368#64) 336 ∗
           RustVecVecU8Own m.Block recPtr dqRec prev ∗ m.Heap pa0 sa0 ∗ Frame))
        (by sep_perm) ?_
      rw [sepExists_sepConj_left]; refine Reaches.exists_left fun srcTail => ?_
      refine Reaches.mono_pre
        (P' := ⌜(recPtr + 24#64).toNat + 344 ≤ 2 ^ 64 ∧ srcTail.length = 336⌝ ∗
          (ctx ∗ regsOwn rb ∗ StackBelow spF stRem ∗
           ptsToUninit spF 368 ∗ ptsToUninit (spF + 368#64) 336 ∗
           RustVecVecU8Own m.Block recPtr dqRec prev ∗
           ptsToU64 (recPtr + 24#64) dqRec vecNoneNicheWord ∗
           ptsTo ((recPtr + 24#64) + 8#64) dqRec srcTail ∗
           m.Heap pa0 sa0 ∗ Frame))
        (by sep_perm) (Reaches.pure_left fun ⟨hsrc344, hst336⟩ => ?_)
      rw [hrb]; sym_steps
      sym_bind_regs rb1
      refine SessionClone0.reaches_mat_uninit (spF + 368#64) 336
        (by sep_frame; exact Entails.rfl) fun tail336 ht336 => ?_
      rw [ptsToUninit_add (addr := spF) (m := 24) (n := 344) (by decide),
          ptsToUninit_add (addr := spF + 24#64) (m := 8) (n := 336) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hwand : emp ⊢
          ((ptsToU64 (spF + 24#64) .full vecNoneNicheWord ∗
            ptsTo (spF + 32#64) .full tail336) -∗
            ∃ₛ t : List (BitVec 8),
              ⌜(spF + 24#64).toNat + 344 ≤ 2 ^ 64 ∧ t.length = 336⌝ ∗
              ptsToU64 (spF + 24#64) .full vecNoneNicheWord ∗
              ptsTo ((spF + 24#64) + 8#64) .full t) := by
        refine sepImp_intro ?_
        rw [emp_sepConj]
        refine Entails.trans ?_ (sepExists_intro _ tail336)
        have hb344 : (spF + 24#64).toNat + 344 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
              Nat.mod_eq_of_lt (by omega)]; omega
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        exact pure_sepConj_intro_left ⟨hb344, ht336⟩ Entails.rfl
      have hpackSrc :
          (ptsToU64 (recPtr + 24#64) dqRec vecNoneNicheWord ∗
           ptsTo (recPtr + 32#64) dqRec srcTail) ⊢
          (∃ₛ t : List (BitVec 8),
            ⌜(recPtr + 24#64).toNat + 344 ≤ 2 ^ 64 ∧ t.length = 336⌝ ∗
            ptsToU64 (recPtr + 24#64) dqRec vecNoneNicheWord ∗
            ptsTo ((recPtr + 24#64) + 8#64) dqRec t) := by
        refine Entails.trans ?_ (sepExists_intro _ srcTail)
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        exact pure_sepConj_intro_left ⟨hsrc344, hst336⟩ Entails.rfl
      have hx23 : rb1.x23 = vecNoneNicheWord := rfl
      refine Reaches.mono_pre
        (by rw [← emp_sepConj (m.Heap pa0 sa0)]; sep_rw [hwand]; sep_rw [hpackSrc]; sep_frame)
        (hk60 rb1 vecNoneNicheWord tail336 rfl rfl rfl rfl hx23 rfl ht336 (simdCsEq_upd hsimd rfl))
    | some sd =>
      have hsdClone := hcurrBnd sd rfl
      dsimp only [OptSessionStructureOwn, optSessCost] at hpa hsa hk60 ⊢
      -- Peek `sd.localIdentityPublic`'s `cap < 2^63` so `cmn x9, #1` is false
      conv => arg 3; pattern (SessionStructureOwn m.Block (recPtr + 24#64) dqRec sd)
              dsimp only [SessionStructureOwn]
      sym_open_inv as ⟨hsrc344⟩
      conv => arg 3; pattern (RustVecU8Own m.Block (recPtr + 24#64) dqRec sd.localIdentityPublic)
              dsimp only [RustVecU8Own]
      sym_open_inv as ⟨lCap, lBuf, hl24, hlLe, hl63, hlNe, hlBnd0⟩
      have hlBnd : (recPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ sd.localIdentityPublic.length ≤ lCap ∧
          lCap < 2 ^ 63 ∧ lBuf ≠ 0#64 ∧ lBuf.toNat + lCap ≤ 2 ^ 64 := ⟨hl24, hlLe, hl63, hlNe, hlBnd0⟩
      have hpackSrcSd :
          (ptsToU64 (recPtr + 24#64) dqRec (BitVec.ofNat 64 lCap) ∗
           ptsToU64 ((recPtr + 24#64) + 8#64) dqRec lBuf ∗
           ptsToU64 ((recPtr + 24#64) + 16#64) dqRec
             (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
           (if lCap = 0 then emp
            else ptsTo lBuf dqRec sd.localIdentityPublic ∗
              if dqRec = .full then
                ptsToUninit (lBuf + BitVec.ofNat 64 sd.localIdentityPublic.length)
                  (lCap - sd.localIdentityPublic.length) ∗ m.Block lBuf lCap
              else emp) ∗
           SessionTail320 m.Block dqRec sd (recPtr + 48#64)) ⊢
          SessionStructureOwn m.Block (recPtr + 24#64) dqRec sd := by
        dsimp only [SessionStructureOwn, SessionTail320]
        refine pure_sepConj_intro_left hsrc344 ?_
        have hloc :
            (ptsToU64 (recPtr + 24#64) dqRec (BitVec.ofNat 64 lCap) ∗
             ptsToU64 ((recPtr + 24#64) + 8#64) dqRec lBuf ∗
             ptsToU64 ((recPtr + 24#64) + 16#64) dqRec
               (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
             (if lCap = 0 then emp
              else ptsTo lBuf dqRec sd.localIdentityPublic ∗
                if dqRec = .full then
                  ptsToUninit (lBuf + BitVec.ofNat 64 sd.localIdentityPublic.length)
                    (lCap - sd.localIdentityPublic.length) ∗ m.Block lBuf lCap
                else emp)) ⊢
            RustVecU8Own m.Block (recPtr + 24#64) dqRec sd.localIdentityPublic := by
          dsimp only [RustVecU8Own]
          refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) lCap)
          refine Entails.trans ?_ (sepExists_intro _ lBuf)
          exact pure_sepConj_intro_left hlBnd Entails.rfl
        sep_rw [hloc]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
      rw [hrb]; sym_steps; sym_branch hcmn
      · exfalso; rw [ofNat64_add_one_ne_zero hl63] at hcmn; cases hcmn
      · refine Reaches.mono_pre (by
            dsimp only [SessionTail320] at hpackSrcSd
            simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpackSrcSd ⊢
            sep_rw [hpackSrcSd]; exact Entails.rfl) ?_
        rw [ptsToUninit_add (addr := spF) (m := 344) (n := 24) (by omega)]
        sym_steps
        have hpure_clone : spF = spF ∧ recPtr + 24#64 = recPtr + 24#64 ∧
            spF.toNat + 344 ≤ 2 ^ 64 ∧ hsdClone.1 = hsdClone.1 := ⟨rfl, rfl, by omega, rfl⟩
        sym_call (hssClone spF (recPtr + 24#64) sd pa0 sa0)
        have hsimd1 := simdCsEq_step hsimd ‹CalleeSavedPreserved _ _›
        have hdst344 : (spF + 24#64).toNat + 344 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
              Nat.mod_eq_of_lt (by omega)]; omega
        sep_rw [sessionStructureOwn_reloc_split m.Block spF (spF + 24#64) sd hdst344]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sym_open_inv as ⟨w0, tail336, hw0_ne, ht336⟩
        sym_steps
        have hm1_pure : tail336.length = 336 ∧ (spF + 368#64).toNat + 336 ≤ 2 ^ 64 ∧
            (spF + 8#64).toNat + 336 ≤ 2 ^ 64 := by
          refine ⟨ht336, ?_, ?_⟩
          · rw [BitVec.toNat_add, show (368#64 : BitVec 64).toNat = 368 from rfl,
                Nat.mod_eq_of_lt (by omega)]; omega
          · rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
                Nat.mod_eq_of_lt (by omega)]; omega
        sym_call (memcpy_in_rt .full tail336 hpl hrt)
        have hsimd2 := simdCsEq_step hsimd1 ‹CalleeSavedPreserved _ _›
        sym_steps to 0x060
        -- Forget `spF .. spF + 344` back to `ptsToUninit spF 344`, merge with `+344..+368` -> `24 + 8 + 336`
        have hmerge344 : (ptsToU64 spF .full w0 ∗ ptsTo (spF + 8#64) .full tail336) =
            ptsTo spF .full (leBytes64 w0 ++ tail336) := by
          have h := ptsTo_append (addr := spF) (dq := .full)
            (bs1 := leBytes64 w0) (bs2 := tail336) (by simp [ht336])
          rw [show (leBytes64 w0).length = 8 by simp] at h
          exact h.symm
        sep_rw [Entails.of_eq hmerge344]
        refine SessionClone0.reaches_forget_ptsTo spF 344
          (by sep_frame; exact Entails.rfl) (by simp [ht336]) ?_
        refine SessionClone0.reaches_merge_uninit spF 344 24 (by decide)
          (by sep_frame; exact Entails.rfl) ?_
        rw [show (344 + 24 : Nat) = 368 from rfl,
            ptsToUninit_add (addr := spF) (m := 24) (n := 344) (by omega),
            ptsToUninit_add (addr := spF + 24#64) (m := 8) (n := 336) (by omega)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sym_bind_regs rb1
        exact Reaches.mono_pre (by sep_frame)
          (hk60 rb1 w0 tail336 rfl rfl rfl rfl rfl hw0_ne ht336 (simdCsEq_upd hsimd2 rfl))
  -- From `+0x060`: clone `prev` via `vec_vec_u8_clone_atom_ok` and `memcpy` `tail336` into `spF + 32`
  intro rb1 w0 tail336 hsp1 h291 h191 h201 h231 hw0_opt ht336 hsimd1
  have hrb1 : rb1 =
      { rb1 with sp := spF, x29 := spF + 0x2c0#64, x19 := sretPtr, x20 := recPtr, x23 := w0 } := by
    cases rb1; dsimp only at *; rw [hsp1, h291, h191, h201, h231]
  conv => arg 3; pattern (RustVecVecU8Own m.Block recPtr dqRec prev); dsimp only [RustVecVecU8Own]
  sym_open_inv as ⟨sCap, sBuf, hs24, hsLe, hs63, hs24_63, hsNe, hsAl, hsBnd0⟩
  have hsBnd : recPtr.toNat + 24 ≤ 2 ^ 64 ∧ prev.length ≤ sCap ∧ sCap < 2 ^ 63 ∧ 24 * sCap < 2 ^ 63 ∧
      sBuf ≠ 0#64 ∧ sBuf.toNat % 8 = 0 ∧ sBuf.toNat + 24 * sCap ≤ 2 ^ 64 :=
    ⟨hs24, hsLe, hs63, hs24_63, hsNe, hsAl, hsBnd0⟩
  rw [rustVecVecU8Own_slice_split m.Block sBuf dqRec sCap prev hsLe]
  have hpackRec :
      (ptsToU64 recPtr dqRec (BitVec.ofNat 64 sCap) ∗
       ptsToU64 (recPtr + 8#64) dqRec sBuf ∗
       ptsToU64 (recPtr + 16#64) dqRec (BitVec.ofNat 64 prev.length) ∗
       RustVecU8SliceOwn m.Block sBuf dqRec prev ∗
       (if sCap = 0 then emp
        else if dqRec = .full then
          ptsToUninit (sBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (sCap - prev.length)) ∗
          m.Block sBuf (24 * sCap)
        else emp) ∗
       OptSessionStructureOwn m.Block (recPtr + 24#64) dqRec curr) ⊢
      SessionRecordRawOwn m.Block recPtr dqRec prev curr := by
    dsimp only [SessionRecordRawOwn]
    refine pure_sepConj_intro_left hrec368 ?_
    have hpv :
        (ptsToU64 recPtr dqRec (BitVec.ofNat 64 sCap) ∗
         ptsToU64 (recPtr + 8#64) dqRec sBuf ∗
         ptsToU64 (recPtr + 16#64) dqRec (BitVec.ofNat 64 prev.length) ∗
         RustVecU8SliceOwn m.Block sBuf dqRec prev ∗
         (if sCap = 0 then emp
          else if dqRec = .full then
            ptsToUninit (sBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (sCap - prev.length)) ∗
            m.Block sBuf (24 * sCap)
          else emp)) ⊢
        RustVecVecU8Own m.Block recPtr dqRec prev := by
      dsimp only [RustVecVecU8Own]
      refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) sCap)
      refine Entails.trans ?_ (sepExists_intro _ sBuf)
      rw [rustVecVecU8Own_slice_split m.Block sBuf dqRec sCap prev hsBnd.2.1]
      exact pure_sepConj_intro_left hsBnd (by sep_perm)
    sep_rw [hpv]; sep_perm
  rw [hrb1]; sym_steps
  have hvc_pure :
      spF = spF ∧ sBuf = sBuf ∧ BitVec.ofNat 64 prev.length = BitVec.ofNat 64 prev.length ∧
      spF.toNat + 24 ≤ 2 ^ 64 ∧ 24 * prev.length ≤ MAX_MALLOC_REQ ∧
      (∀ v ∈ prev, v.length ≤ MAX_MALLOC_REQ) ∧
      vecVecU8ClonePhysCost prev ≤ pa0 - optSessCost ssPhys curr ∧
      vecVecU8CloneSlotsCost prev ≤ sa0 - optSessCost ssSlots curr :=
    ⟨rfl, rfl, rfl, by omega, h24Max, hallMax, by omega, by omega⟩
  sym_call (vec_vec_u8_clone_atom_ok m m.Block spF sBuf dqRec prev
    (pa0 - optSessCost ssPhys curr) (sa0 - optSessCost ssSlots curr)
    hpl halloc hrt hm)
  have hsimd2 := simdCsEq_step hsimd1 ‹CalleeSavedPreserved _ _›
  sep_rw [hpackRec]
  sym_steps
  have hm2_pure : tail336.length = 336 ∧ (spF + 32#64).toNat + 336 ≤ 2 ^ 64 ∧
      (spF + 368#64).toNat + 336 ≤ 2 ^ 64 := by
    refine ⟨ht336, ?_, ?_⟩
    · rw [BitVec.toNat_add, show (32#64 : BitVec 64).toNat = 32 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
    · rw [BitVec.toNat_add, show (368#64 : BitVec 64).toNat = 368 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
  sym_call (memcpy_in_rt .full tail336 hpl hrt)
  have hsimd3 := simdCsEq_step hsimd2 ‹CalleeSavedPreserved _ _›
  have hwand_elim :
      (((ptsToU64 (spF + 24#64) .full w0 ∗ ptsTo (spF + 32#64) .full tail336) -∗
         OptSessionStructureOwn m.Block (spF + 24#64) .full curr) ∗
       ptsToU64 (spF + 24#64) .full w0 ∗
       ptsTo (spF + 32#64) .full tail336) ⊢
      OptSessionStructureOwn m.Block (spF + 24#64) .full curr :=
    Entails.trans (by sep_perm)
      (sepImp_mp (ptsToU64 (spF + 24#64) .full w0 ∗ ptsTo (spF + 32#64) .full tail336)
        (OptSessionStructureOwn m.Block (spF + 24#64) .full curr))
  sep_rw [hwand_elim]
  refine SessionClone0.reaches_forget_ptsTo (spF + 368#64) 336
    (by sep_frame; exact Entails.rfl) ht336 ?_
  sym_bind_regs rbN
  exact Reaches.mono_pre (by sep_frame)
    (hk rbN w0 rfl rfl rfl rfl rfl hw0_opt (simdCsEq_upd hsimd3 rfl))

end LibsignalBinary.Proofs.Protocol.SessionEncode5b
