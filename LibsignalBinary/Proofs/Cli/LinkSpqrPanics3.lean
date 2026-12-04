/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkSpqrPanicsEkCt2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkSpqrPanics1 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.InitApiDefs
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.TopApiJoin
import LibsignalBinary.Proofs.Spqr.TopApiReloc
import LibsignalBinary.Proofs.Spqr.TopApiNegotiateBase
import LibsignalBinary.Proofs.Spqr.TopApiNegotiateMatrixHelpers
import LibsignalBinary.Proofs.Spqr.TopApiV1Encode
import LibsignalBinary.Proofs.Spqr.TopApiV1Chain
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import LibsignalBinary.Proofs.SpqrV1Sync.ChainSync
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TopRecv
import LibsignalBinary.Proofs.Cli.LinkSpqrPanicsAux
import LibsignalBinary.Proofs.Cli.LinkSpqrPanics2

/-!
# SPQR `spqr::recv` Negotiation Dispatch & `spqr_recv_panic_of_deps_ok` (`Cli.LinkSpqrPanics3`)

Post-`decode_state` stack relocation, version-negotiation matrix dispatch (V1 vs Greater), and
`spqr_recv_panic_of_deps_ok` for `spqrRecvSym` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkSpqrPanics3

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk Dfrac Entails MachineRegs Reaches SepPersistent SepProp StackBelow
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn ptsTo_nil ptsTo_append
  emp_sepConj sepConj_assoc sepConj_mono_right sepConj_elim_left sepExists_intro sepExists_elim
  sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_intro_left pure_sepConj_elim_left)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Bytes Chain Direction Epoch Message MlKem States
  VersionNegotiationPB chainFrom pbToPqRatchetState recv spqrAuthApi spqrDeps spqrHkdfWith spqrPolyApi)
open CryptoVerification.SpqrV1Sync.ChainSync (ChainOk dparams)
open CryptoVerification.SpqrV1Sync.SendTotal (BOk RecvSmallTight)
open CryptoVerification.SpqrV1Sync.TopSync (topPb vnOf)
open LibsignalBinary.Proofs.Spqr.Defs (spqrRecvSym vecNoneNicheWord SpqrByteVecOwn
  OptChainParamsPBOwn ChainPBOwn OptChainPBOwn ChainOwn ChainResultOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word nicheMinus3Word
  OptPqRatchetInnerPBOwn PqRatchetStatePBOwn PqRatchetStateResultOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (spqrDecodeStateSpec_frameX16 spqrDecodeStateSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrRecvAtom statesRecvAtom)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Spqr.ChainDefs (chainRecvKeyAtom add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (SpqrTopApiPlacement SpqrTopApiCodeCtx
  chainFromPbSpec_frameX16 chainFromPbSpec_frameX30 chainNewSpec_frameX16 chainNewSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (SpqrTopApiDeps)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (OptVnWordOwn optVnPB_to_word)
open LibsignalBinary.Proofs.Spqr.TopApiReloc (recvRelocFacts_ok)
open LibsignalBinary.Proofs.Spqr.TopApiNegotiateBase (recvScratch160_eq bring_to_front
  spF_off_ok spF_self_ok reaches_clamp_budget2_4th chainOwn_word0_front ptsTo_80_chain_split)
open LibsignalBinary.Proofs.Spqr.TopApiNegotiateMatrixHelpers (spqrDecodeState_eq_map
  reaches_pull_pure_any reaches_front3 reaches_front4)
open LibsignalBinary.Proofs.Spqr.TopApiV1Encode (reaches_entails_4th reaches_exists_4th
  reaches_forget_4th reaches_merge_uninit_4th spF_align16)
open LibsignalBinary.Proofs.Spqr.TopApiV1Chain (ptsTo_pair128 add_one_ne_zero_of_ne_niche)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight)
open LibsignalBinary.Proofs.Cli.LinkSpqrPanicsAux (reaches_false_of_call)
open LibsignalBinary.Proofs.Cli.LinkSpqrPanicsEkCt2 (statesRecvCt1AckBytePanicSpec)
open LibsignalBinary.Proofs.Cli.LinkSpqrPanics1 (topStateTight_recv_panic_cases
  chainRecvKeyPanicBudgetSpec chainRecvKeyPanicBudgetSpec_frameX16
  chainRecvKeyPanicBudgetSpec_frameX30 spqrRecvPanicBranchCost spqrRecvPanicStackNeed
  spqrRecvPanicSpec split_uninit_zero split_uninit_off recv_panic_to_138)
open LibsignalBinary.Proofs.Cli.LinkSpqrPanics2 (bytes_eq_leBytes64 leBytes128_word128_eq
  recv_panic_v1_from_318)

attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  spqrDecodeStateSpec_frameX16 spqrDecodeStateSpec_frameX30
  chainFromPbSpec_frameX16 chainFromPbSpec_frameX30
  chainNewSpec_frameX16 chainNewSpec_frameX30
  chainRecvKeyPanicBudgetSpec_frameX16 chainRecvKeyPanicBudgetSpec_frameX30

/-! ## 1. `OptVnWordOwn` 48-Byte Stack Relocation Split -/

private theorem optVnWord_split_top (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (vnWord : BitVec 64) (dir : Direction) (ak : Bytes) (opt : Option VersionNegotiationPB)
    (hvn : opt = none ∨ opt = some (vnOf dir ak)) :
    OptVnWordOwn block ptr vnWord opt ⊢
      ∃ₛ b16a b8 b16b : List (BitVec 8), ∃ₛ Hvn : SepProp,
        ⌜ptr.toNat + 0x30 ≤ 2 ^ 64 ∧ vnWord ≠ nicheMinus2Word ∧
          b16a.length = 16 ∧ b8.length = 8 ∧ b16b.length = 16 ∧
          (∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
            (ptsToU64 dst .full vnWord ∗ ptsTo (dst + 8#64) .full b16a ∗
              ptsTo (dst + 0x18#64) .full b8 ∗ ptsTo (dst + 0x20#64) .full b16b ∗ Hvn) ⊢
            OptVnWordOwn block dst vnWord opt)⌝ ∗
        ptsToU64 ptr .full vnWord ∗ ptsTo (ptr + 8#64) .full b16a ∗
        ptsTo (ptr + 0x18#64) .full b8 ∗ ptsTo (ptr + 0x20#64) .full b16b ∗ Hvn := by
  rcases hvn with rfl | rfl
  · unfold OptVnWordOwn; dsimp only
    refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨hb, htail, hvnw⟩ => ?_
    subst hvnw
    let b16a := tail.take 16; let b8 := (tail.drop 16).take 8; let b16b := tail.drop 24
    have hl16a : b16a.length = 16 := by simp [b16a, htail]
    have hl8 : b8.length = 8 := by simp [b8, htail]
    have hl16b : b16b.length = 16 := by simp [b16b, htail]
    have hcat : tail = b16a ++ (b8 ++ b16b) := by
      dsimp [b16a, b8, b16b]; rw [← List.drop_drop (i := 8) (j := 16), List.take_append_drop 8 (tail.drop 16), List.take_append_drop 16 tail]
    have hsp : ∀ p : BitVec 64, p.toNat + 0x30 ≤ 2 ^ 64 →
        ptsTo (p + 8#64) .full tail = (ptsTo (p + 8#64) .full b16a ∗ ptsTo (p + 0x18#64) .full b8 ∗ ptsTo (p + 0x20#64) .full b16b) := by
      intro p hp
      have ha18 : (p + 8#64) + 16#64 = p + 0x18#64 := by rw [BitVec.add_assoc]; rfl
      have ha20 : (p + 0x18#64) + 8#64 = p + 0x20#64 := by rw [BitVec.add_assoc]; rfl
      have hp8 := add_ofNat_bound (ptr := p) (n1 := 8) (n2 := 40) hp
      have hp18 : (p + 0x18#64).toNat + 24 ≤ 2 ^ 64 := ha18 ▸ add_ofNat_bound (n1 := 16) (n2 := 24) hp8
      conv_lhs => rw [hcat]
      rw [ptsTo_append (by rw [List.length_append]; omega), hl16a, ha18, ptsTo_append (by omega), hl8, ha20]
    rw [hsp ptr hb]
    refine Entails.trans ?_ (sepExists_intro _ b16a); refine Entails.trans ?_ (sepExists_intro _ b8)
    refine Entails.trans ?_ (sepExists_intro _ b16b); refine Entails.trans ?_ (sepExists_intro _ emp)
    refine pure_sepConj_intro_left ⟨hb, by decide, hl16a, hl8, hl16b, fun dst hdst => ?_⟩ (by sep_cancel)
    refine Entails.trans ?_ (sepExists_intro _ tail)
    refine pure_sepConj_intro_left ⟨hdst, htail, rfl⟩ ?_; rw [hsp dst hdst]; sep_cancel
  · unfold OptVnWordOwn; dsimp only
    refine sepExists_elim fun cap => sepExists_elim fun bufPtr => sepExists_elim fun pad => ?_
    refine pure_sepConj_elim_left fun ⟨hb, hpad, hvnw, hlen, hcap, hnz, hbuf⟩ => ?_
    have hne2 : vnWord ≠ nicheMinus2Word := by
      rw [hvnw]; intro hz; have hto : (BitVec.ofNat 64 cap).toNat = cap := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hz] at hto; unfold nicheMinus2Word at hto; simp at hto; omega
    let vn := vnOf dir ak
    have hcp : vn.chainParams = some dparams := rfl
    conv_lhs => rw [hcp]; unfold OptChainParamsPBOwn ptsToU32; dsimp only
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ⌜(ptr + 0x18#64).toNat + 12 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun _ => ?_
    let b16a := leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 vn.authKey.length)
    let b8 := leBytes32 1#32 ++ leBytes32 dparams.maxJump
    let b16b := (leBytes32 dparams.maxOooKeys ++ leBytes32 vn.direction) ++ (leBytes32 vn.minVersion ++ pad)
    let Hvn : SepProp := if cap = 0 then emp else
      ptsTo bufPtr .full vn.authKey ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗ block bufPtr cap
    have hl16a : b16a.length = 16 := rfl; have hl8 : b8.length = 8 := rfl
    have hl16b : b16b.length = 16 := by dsimp [b16b]; rw [List.length_append, List.length_append, List.length_append, hpad]; rfl
    have hpair8 : ∀ p : BitVec 64, (ptsToU64 (p + 8#64) .full bufPtr ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 vn.authKey.length)) = ptsTo (p + 8#64) .full b16a := by
      intro p; have ha : (p + 8#64) + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
      rw [← ha, ptsToU64_pair_eq]
    have hj8_16 : ∀ p : BitVec 64, p.toNat + 0x30 ≤ 2 ^ 64 →
        (ptsTo (p + 0x18#64) .full (leBytes32 1#32) ∗ ptsTo ((p + 0x18#64) + 4#64) .full (leBytes32 dparams.maxJump) ∗
          ptsTo ((p + 0x18#64) + 8#64) .full (leBytes32 dparams.maxOooKeys) ∗ ptsTo (p + 0x24#64) .full (leBytes32 vn.direction) ∗
          ptsTo (p + 0x28#64) .full (leBytes32 vn.minVersion) ∗ ptsTo (p + 0x2c#64) .full pad) =
        (ptsTo (p + 0x18#64) .full b8 ∗ ptsTo (p + 0x20#64) .full b16b) := by
      intro p _
      have ha20 : (p + 0x18#64) + 8#64 = p + 0x20#64 := by rw [BitVec.add_assoc]; rfl
      have ha24 : (p + 0x20#64) + 4#64 = p + 0x24#64 := by rw [BitVec.add_assoc]; rfl
      have ha28 : (p + 0x20#64) + 8#64 = p + 0x28#64 := by rw [BitVec.add_assoc]; rfl
      have ha2c : (p + 0x28#64) + 4#64 = p + 0x2c#64 := by rw [BitVec.add_assoc]; rfl
      conv_rhs =>
        dsimp [b8, b16b]; rw [ptsTo_append (by decide), show (leBytes32 1#32).length = 4 from rfl,
          ptsTo_append (by rw [List.length_append, List.length_append]; change (4 + 4) + (4 + pad.length) ≤ 2 ^ 64; rw [hpad]; decide),
          ptsTo_append (by change 4 + 4 ≤ 2 ^ 64; decide),
          show (leBytes32 dparams.maxOooKeys).length = 4 from rfl, ha24, show (leBytes32 dparams.maxOooKeys ++ leBytes32 vn.direction).length = 8 from rfl, ha28,
          ptsTo_append (by change 4 + pad.length ≤ 2 ^ 64; rw [hpad]; decide), show (leBytes32 vn.minVersion).length = 4 from rfl, ha2c]
      rw [ha20]; simp only [sepConj_assoc]
    have hrec : ∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
        (ptsToU64 dst .full vnWord ∗ ptsTo (dst + 8#64) .full b16a ∗ ptsTo (dst + 0x18#64) .full b8 ∗ ptsTo (dst + 0x20#64) .full b16b ∗ Hvn) ⊢
        OptVnWordOwn block dst vnWord (some vn) := by
      intro dst hdst
      have hdst18 := add_ofNat_bound (ptr := dst) (n1 := 24) (n2 := 12) (by omega)
      unfold OptVnWordOwn; dsimp only; rw [hcp]; unfold OptChainParamsPBOwn ptsToU32; dsimp only
      refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      refine Entails.trans ?_ (sepExists_intro _ pad)
      refine pure_sepConj_intro_left ⟨hdst, hpad, hvnw, hlen, hcap, hnz, hbuf⟩ ?_
      have hpd := (hpair8 dst).symm; unfold ptsToU64 at hpd ⊢
      rw [hvnw]; sep_rw [Entails.of_eq hpd]; sep_rw [Entails.of_eq (hj8_16 dst hdst).symm]
      sep_rw [pure_sepConj_intro_left hdst18 (Entails.rfl : ptsTo (dst + 0x18#64) .full (leBytes32 1#32) ⊢ _)]
      dsimp only [Hvn]; sep_cancel
    refine Entails.trans ?_ (sepExists_intro _ b16a); refine Entails.trans ?_ (sepExists_intro _ b8)
    refine Entails.trans ?_ (sepExists_intro _ b16b); refine Entails.trans ?_ (sepExists_intro _ Hvn)
    refine pure_sepConj_intro_left ⟨hb, hne2, hl16a, hl8, hl16b, hrec⟩ ?_
    have hpp := hpair8 ptr; unfold ptsToU64 at hpp ⊢
    rw [← hvnw]; sep_rw [Entails.of_eq hpp]; sep_rw [Entails.of_eq (hj8_16 ptr hb)]; dsimp only [Hvn]; sep_cancel

/-! ## 2. Top-Level `spqrRecvSym` Panic Assembly -/

private theorem split_panic_sn {d1 d2 d3 d4 d5 d6 d7 d8 sp rk : Nat} :
    let sn0 := 0x1380 + Nat.max 16 (Nat.max d1 (Nat.max d2 (Nat.max d3
      (Nat.max d4 (Nat.max d5 (Nat.max d6 (Nat.max d7 (Nat.max d8 (Nat.max sp rk)))))))))
    0x1380 ≤ sn0 ∧ 16 ≤ sn0 - 0x1380 ∧ d1 ≤ sn0 - 0x1380 ∧ d2 ≤ sn0 - 0x1380 ∧
      d3 ≤ sn0 - 0x1380 ∧ d4 ≤ sn0 - 0x1380 ∧ d5 ≤ sn0 - 0x1380 ∧ d6 ≤ sn0 - 0x1380 ∧
      d7 ≤ sn0 - 0x1380 ∧ d8 ≤ sn0 - 0x1380 ∧ sp ≤ sn0 - 0x1380 ∧ rk ≤ sn0 - 0x1380 := by
  dsimp only; rw [Nat.add_sub_cancel_left]
  have l (a b : Nat) : a ≤ Nat.max a b := by unfold Nat.max; omega
  have s {a b c : Nat} (h : a ≤ c) : a ≤ Nat.max b c := Nat.le_trans h (by unfold Nat.max; omega)
  exact ⟨Nat.le_add_right _ _, l _ _, s (l _ _), s (s (l _ _)), s (s (s (l _ _))), s (s (s (s (l _ _)))), s (s (s (s (s (l _ _))))), s (s (s (s (s (s (l _ _)))))),
    s (s (s (s (s (s (s (l _ _))))))), s (s (s (s (s (s (s (s (l _ _)))))))), s (s (s (s (s (s (s (s (s (l _ _))))))))), s (s (s (s (s (s (s (s (s (s (Nat.le_refl _))))))))))⟩

set_option maxHeartbeats 1200000 in
/-- Verifies `spqrRecvSym` (`spqr::recv`) on reachable panics given `SpqrTopApiDeps` and callee panic contracts. -/
theorem spqr_recv_panic_of_deps_ok (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (statesPanicPhys statesPanicSlots : States spqrPolyApi (spqrAuthApi F) → Message spqrPolyApi → Nat)
    (rkPanicPhys rkPanicSlots : Chain → Epoch → BitVec 32 → Nat)
    (statesPanicSN rkPanicSN : Nat) (abortPre : SepProp)
    (stateVecPtr msgVecPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stateBs msgBs : List (BitVec 8)) (physAvail slotsAvail stackNeed : Nat)
    (hpl : SpqrTopApiPlacement pl) (hcode : ctx ⊢ SpqrTopApiCodeCtx pl)
    (hstates_panic : ∀ outPtr selfPtr msgPtr dqM st msg pa sa,
      BOk st → (st.recv K msg).isPanic = true →
      AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
        (statesRecvCt1AckBytePanicSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqM st msg abortPre
          pa sa (statesPanicPhys st msg) (statesPanicSlots st msg) statesPanicSN))
    (hchain_recv_panic : ∀ {ak dir sec sCtr rSet} sretP selfP ch ep idx pa sa,
      ChainOk F ak dir sec sCtr rSet ch → RecvSmallTight ch →
      AbiCallOk onExit (pl.atomAddr chainRecvKeyAtom.id) ctx
        (chainRecvKeyPanicBudgetSpec F m.Heap m.Block sretP selfP ch ep idx abortPre
          pa sa (rkPanicPhys ch ep idx) (rkPanicSlots ch ep idx) rkPanicSN))
    (hstack : spqrRecvPanicStackNeed d statesPanicSN rkPanicSN ≤ stackNeed) :
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (spqrRecvPanicSpec F K m.Heap m.Block stateVecPtr msgVecPtr sretPtr dqSt dqMsg stateBs msgBs abortPre
        physAvail slotsAvail
        (spqrRecvPanicBranchCost F K d.decodePhys d.msgDeserPhys d.statesFromPbPhys d.statesRecvPhys
          statesPanicPhys d.chainFromPbPhys d.chainNewPhys d.chainFromPhys d.chainAddEpochPhys rkPanicPhys stateBs msgBs)
        (spqrRecvPanicBranchCost F K d.decodeSlots d.msgDeserSlots d.statesFromPbSlots d.statesRecvSlots
          statesPanicSlots d.chainFromPbSlots d.chainNewSlots d.chainFromSlots d.chainAddEpochSlots rkPanicSlots stateBs msgBs)
        stackNeed) := by
  let sn0 := spqrRecvPanicStackNeed d statesPanicSN rkPanicSN
  refine AbiCallOk.conseq (spec := spqrRecvPanicSpec F K m.Heap m.Block stateVecPtr msgVecPtr sretPtr dqSt dqMsg
    stateBs msgBs abortPre physAvail slotsAvail _ _ sn0) hstack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  have hcode_recv : ctx ⊢ CodeAtomLoaded spqrRecvAtom pl := Entails.trans hcode (sepConj_elim_left _ _)
  have hven_144 := hpl.ven_0x144; have hven_194 := hpl.ven_0x194; have hven_208 := hpl.ven_0x208
  have hven_2a4 := hpl.ven_0x2a4; have hven_b7c := hpl.ven_0xb7c
  rw [hpl.sym_recv]; apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [spqrRecvPanicSpec]
  refine Reaches.mono_pre (by sep_perm :
    _ ⊢ ⌜rb.x0 = stateVecPtr ∧ rb.x1 = msgVecPtr ∧ rb.x8 = sretPtr ∧
      stateVecPtr ≠ 0#64 ∧ stateVecPtr.toNat % 8 = 0 ∧ stateVecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      msgVecPtr ≠ 0#64 ∧ msgVecPtr.toNat % 8 = 0 ∧ msgVecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
      TopStateTight F K stateBs ∧ msgBs.length < 2 ^ 61 ∧
      (recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs).isPanic = true ∧
      spqrRecvPanicBranchCost F K d.decodePhys d.msgDeserPhys d.statesFromPbPhys d.statesRecvPhys
        statesPanicPhys d.chainFromPbPhys d.chainNewPhys d.chainFromPhys d.chainAddEpochPhys rkPanicPhys stateBs msgBs ≤ physAvail ∧
      spqrRecvPanicBranchCost F K d.decodeSlots d.msgDeserSlots d.statesFromPbSlots d.statesRecvSlots
        statesPanicSlots d.chainFromPbSlots d.chainNewSlots d.chainFromSlots d.chainAddEpochSlots rkPanicSlots stateBs msgBs ≤ slotsAvail⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp sn0 ∗ SpqrByteVecOwn m.Block msgVecPtr dqMsg msgBs ∗
        (ptsToUninit sretPtr 0x30 ∗ SpqrByteVecOwn m.Block stateVecPtr dqSt stateBs ∗
          m.Heap physAvail slotsAvail ∗ abortPre))) ?_
  refine Reaches.pure_left fun hpre0 => ?_
  rcases hpre0 with ⟨hx0, hx1, hx8, hst_nz, hst_al, hst_bnd, hmsg_nz, hmsg_al, _, hsret_nz, hsret_al, hsret_bnd, htight, hmsg_lt61, hpan, hphys, hslots⟩
  have hbudgets0 : ∀ _ : Unit, _ ∧ _ := fun () => ⟨hphys, hslots⟩
  obtain ⟨w, mp, rest1, rest2, idx64, hw, hst_len, hmp, hms_eq, hd1, hep_nz, hd2, hlt32, hidx_eq, hdec_top, hcase⟩ :=
    topStateTight_recv_panic_cases htight hpan
  let statePb := topPb w.st w.vn? w.ch?
  unfold spqrRecvPanicBranchCost at hphys hslots
  rw [hmp, hdec_top] at hphys hslots; dsimp only at hphys hslots
  have hdec_pa : d.decodePhys stateBs ≤ physAvail := Nat.le_trans (Nat.le_add_right _ _) hphys
  have hdec_sa : d.decodeSlots stateBs ≤ slotsAvail := Nat.le_trans (Nat.le_add_right _ _) hslots
  have hbudgets1 : ∀ _ : Unit, _ ∧ _ := fun () => ⟨hphys, hslots⟩
  clear htight hpan hphys hslots
  have hst_lt62 : stateBs.length < 2 ^ 62 := Nat.lt_of_le_of_lt hst_len (by decide)
  obtain ⟨hsn0_ge, hsn16, hsn_dec, hsn_md, hsn_fpb, hsn_sr, hsn_cfpb, hsn_cn, hsn_cf, hsn_cae, hsn_sp, hsn_rkp⟩ :=
    split_panic_sn (d1 := d.decodeSN) (d2 := d.msgDeserSN) (d3 := d.statesFromPbSN) (d4 := d.statesRecvSN)
      (d5 := d.chainFromPbSN) (d6 := d.chainNewSN) (d7 := d.chainFromSN) (d8 := d.chainAddEpochSN)
      (sp := statesPanicSN) (rk := rkPanicSN)
  refine Reaches.mono_post
    (fun _ => Entails.trans (by rw [← emp_sepConj ⌜False⌝]; sep_perm : (⌜False⌝ : SepProp) ⊢ ⌜False⌝ ∗ emp)
      (pure_sepConj_elim_left False.elim)) ?_
  refine recv_panic_to_138 m hcode_recv rb sn0 stateVecPtr msgVecPtr sretPtr dqMsg msgBs rest1 rest2 mp idx64
    _ hsp hsn0_ge hx0 hx1 hx8 hmsg_nz hmsg_al hmsg_lt61 hms_eq hd1 hep_nz hd2 hlt32
    fun cur138 remPtr R_frame hsp_bound hsp138 hx29_138 hx0_138 hx19_138 hx22_138 hx21_138 hx25_138 hx24_138 hx23_138 hrem_ptr => ?_
  let spF := rb.sp - 0x1380#64
  let fp := rb.sp - 0x60#64
  refine reaches_pull_pure_any (sn0 - 0x1380 ≤ spF.toNat)
    (by
      sep_rw [show StackBelow spF (sn0 - 0x1380) ⊢ ⌜sn0 - 0x1380 ≤ spF.toNat⌝ ∗ StackBelow spF (sn0 - 0x1380) by
        unfold StackBelow; exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)]
      sep_frame; exact Entails.rfl)
    fun hsb_le => ?_
  have h16 : 16 ≤ spF.toNat := Nat.le_trans hsn16 hsb_le
  have hal : spF.toNat % 16 = 0 := spF_align16 hsp hsp_bound
  have hbnd : spF.toNat + 0x1380 < 2 ^ 64 := by
    have hsub := BitVec.toNat_sub_of_le (x := rb.sp) (y := 0x1380#64) (by rw [BitVec.le_def]; exact hsp_bound)
    have hlt := rb.sp.isLt; dsimp [spF]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hsub; omega
  have hfp_sub : ∀ (off1 off2 : BitVec 64), (0x1320#64 : BitVec 64) - off1 = off2 → fp - off1 = spF + off2 := by
    intro off1 off2 ho; rw [← ho]; dsimp only [fp, spF]
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
        ← BitVec.add_assoc, BitVec.add_assoc rb.sp (-0x1380#64) 0x1320#64]; rfl
  obtain ⟨hsp0_nz, hsp0_al, hsp0_bnd⟩ := spF_self_ok 0x160 h16 hal hbnd
  have hsp0_bnd30 := (spF_self_ok 0x30 h16 hal hbnd).2.2
  have h20_bnd140 := (spF_off_ok 0x20 0x140 h16 hal hbnd).2.2
  have h30_bnd50 := (spF_off_ok 0x30 0x50 h16 hal hbnd).2.2
  have h80_bnde0 := (spF_off_ok 0x80 0xe0 h16 hal hbnd).2.2
  obtain ⟨h790_nz, h790_al, h790_bnd⟩ := spF_off_ok 0x790 0x160 h16 hal hbnd
  have h7b0_bnd140 := (spF_off_ok 0x7b0 0x140 h16 hal hbnd).2.2
  have h7c0_bnd50 := (spF_off_ok 0x7c0 0x50 h16 hal hbnd).2.2
  have h810_bnde0 := (spF_off_ok 0x810 0xe0 h16 hal hbnd).2.2
  rw [split_uninit_zero spF 0x160#64 0x160 0x11c0 0x1320,
      split_uninit_off spF 0x160#64 0x790#64 0x630 0xb90 0x11c0,
      split_uninit_off spF 0x790#64 0x8f0#64 0x160 0xa30 0xb90,
      split_uninit_off spF 0x8f0#64 0xb50#64 0x260 0x7d0 0xa30,
      split_uninit_off spF 0xb50#64 0xb60#64 16 0x7c0 0x7d0,
      split_uninit_off spF 0xb60#64 0xb68#64 8 0x7b8 0x7c0]
  conv in regsOwn _ => rw [show cur138 = { cur138 with sp := spF, x29 := fp, x0 := stateVecPtr, x19 := sretPtr } by
    cases cur138; dsimp [spF, fp] at hsp138 hx29_138 hx0_138 hx19_138 ⊢
    subst hsp138 hx29_138 hx0_138 hx19_138; rfl]
  dsimp only [spF] at *
  simp only [sepConj_assoc]
  sym_steps
  sym_call (d.decode_state_ok stateVecPtr ((rb.sp - 0x1380#64) + 0x790#64) dqSt stateBs physAvail slotsAvail)
  refine reaches_clamp_budget2_4th m ?_
  let pa := physAvail - d.decodePhys stateBs
  let sa := slotsAvail - d.decodeSlots stateBs
  have hmap := spqrDecodeState_eq_map F K stateBs
  unfold CryptoVerification.LibsignalSpqrV1.spqrDecodeState at hmap
  rw [hmap, hdec_top]
  dsimp only [Functor.map, Except.map, PqRatchetStateResultOwn]
  unfold PqRatchetStatePBOwn pbToPqRatchetState; dsimp only [statePb, topPb]; rw [Option.map_some]
  refine reaches_pull_pure_any (((rb.sp - 0x1380#64) + 0x790#64).toNat + 0x160 ≤ 2 ^ 64)
    (by sep_frame; exact Entails.rfl) fun _ => ?_
  have ha7c0 : ((rb.sp - 0x1380#64) + 0x790#64) + 0x30#64 = (rb.sp - 0x1380#64) + 0x7c0#64 := by rw [BitVec.add_assoc]; rfl
  have ha810 : ((rb.sp - 0x1380#64) + 0x790#64) + 0x80#64 = (rb.sp - 0x1380#64) + 0x810#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha7c0, ha810]
  have hrel := recvRelocFacts_ok F m.Block
  sym_bind_regs rDecOk
  refine reaches_front3 ctx (regsOwn rDecOk) (StackBelow (rb.sp - 0x1380#64) (sn0 - 0x1380))
    (sepConj_mono_right ctx (by sep_frame; exact Entails.rfl)) ?_
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
    (optVnPB_to_word m.Block ((rb.sp - 0x1380#64) + 0x790#64) w.vn?) ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]; apply Reaches.exists_left; intro vnWord
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
    (optVnWord_split_top m.Block ((rb.sp - 0x1380#64) + 0x790#64) vnWord w.dir w.authKey w.vn? hw.htop.hvn) ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply Reaches.exists_left; intro b16a; apply Reaches.exists_left; intro b8
  apply Reaches.exists_left; intro b16b; apply Reaches.exists_left; intro Hvn
  refine reaches_pull_pure_any (((rb.sp - 0x1380#64) + 0x790#64).toNat + 0x30 ≤ 2 ^ 64 ∧ vnWord ≠ nicheMinus2Word ∧
      b16a.length = 16 ∧ b8.length = 8 ∧ b16b.length = 16 ∧
      (∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
        (ptsToU64 dst .full vnWord ∗ ptsTo (dst + 8#64) .full b16a ∗
          ptsTo (dst + 0x18#64) .full b8 ∗ ptsTo (dst + 0x20#64) .full b16b ∗ Hvn) ⊢
        OptVnWordOwn m.Block dst vnWord w.vn?))
    (by sep_frame; exact Entails.rfl) fun ⟨_, hvn_ne2, hl16a, hl8, hl16b, hrec_vn⟩ => ?_
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
    (hrel.reloc_opt_chain_pb (w.ch?.map Chain.intoPb) ((rb.sp - 0x1380#64) + 0x7c0#64) h7c0_bnd50) ?_
  refine reaches_exists_4th fun bs80 => reaches_exists_4th fun Hch => ?_
  simp only [sepConj_assoc]
  refine reaches_pull_pure_any (bs80.length = 80 ∧ ∀ dst : BitVec 64, dst.toNat + 0x50 ≤ 2 ^ 64 →
      (ptsTo dst .full bs80 ∗ Hch) ⊢ OptChainPBOwn m.Block dst .full (w.ch?.map Chain.intoPb))
    (by sep_frame; exact Entails.rfl) fun ⟨hbs80, hrec_ch⟩ => ?_
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
    (hrel.reloc_opt_inner_pb (some (.v1 w.st.into_pb)) ((rb.sp - 0x1380#64) + 0x810#64) h810_bnde0) ?_
  refine reaches_exists_4th fun bs224 => reaches_exists_4th fun Hin => ?_
  simp only [sepConj_assoc]
  refine reaches_pull_pure_any (bs224.length = 224 ∧ ∀ dst : BitVec 64, dst.toNat + 0xe0 ≤ 2 ^ 64 →
      (ptsTo dst .full bs224 ∗ Hin) ⊢ OptPqRatchetInnerPBOwn m.Block dst .full (some (.v1 w.st.into_pb)))
    (by sep_frame; exact Entails.rfl) fun ⟨hbs224, hrec_in⟩ => ?_
  have ha798 : ((rb.sp - 0x1380#64) + 0x790#64) + 8#64 = (rb.sp - 0x1380#64) + 0x798#64 := by rw [BitVec.add_assoc]; rfl
  have ha7a8 : ((rb.sp - 0x1380#64) + 0x790#64) + 0x18#64 = (rb.sp - 0x1380#64) + 0x7a8#64 := by rw [BitVec.add_assoc]; rfl
  have ha7b0 : ((rb.sp - 0x1380#64) + 0x790#64) + 0x20#64 = (rb.sp - 0x1380#64) + 0x7b0#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha798, ha7a8, ha7b0]
  let bs320 := b16b ++ (bs80 ++ bs224)
  have hbs320 : bs320.length = 320 := by dsimp [bs320]; rw [List.length_append, List.length_append, hl16b, hbs80, hbs224]
  have hjoin_src : (ptsTo ((rb.sp - 0x1380#64) + 0x7b0#64) .full b16b ∗
      ptsTo ((rb.sp - 0x1380#64) + 0x7c0#64) .full bs80 ∗ ptsTo ((rb.sp - 0x1380#64) + 0x810#64) .full bs224) =
      ptsTo ((rb.sp - 0x1380#64) + 0x7b0#64) .full bs320 := by
    have hc : ((rb.sp - 0x1380#64) + 0x7b0#64) + 16#64 = (rb.sp - 0x1380#64) + 0x7c0#64 := by rw [BitVec.add_assoc]; rfl
    have hi : ((rb.sp - 0x1380#64) + 0x7c0#64) + 80#64 = (rb.sp - 0x1380#64) + 0x810#64 := by rw [BitVec.add_assoc]; rfl
    have hbc : ((rb.sp - 0x1380#64) + 0x7c0#64).toNat + 304 ≤ 2 ^ 64 := hc ▸ add_ofNat_bound (n1 := 16) (n2 := 304) h7b0_bnd140
    dsimp [bs320]; rw [ptsTo_append (by rw [List.length_append]; omega), hl16b, hc, ptsTo_append (by omega), hbs80, hi]
  refine reaches_front3 ctx (regsOwn rDecOk) (StackBelow (rb.sp - 0x1380#64) (sn0 - 0x1380))
    (sepConj_mono_right ctx (by sep_frame; exact Entails.rfl)) ?_
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq hjoin_src) ?_
  have hb8_eq := bytes_eq_leBytes64 hl8
  rw [hb8_eq, split_uninit_zero (rb.sp - 0x1380#64) 8#64 8 0x158 0x160,
      split_uninit_off (rb.sp - 0x1380#64) 8#64 0x18#64 16 0x148 0x158,
      split_uninit_off (rb.sp - 0x1380#64) 0x18#64 0x20#64 8 0x140 0x148]
  have hvn_add2 : vnWord + 2#64 ≠ 0#64 := by
    unfold nicheMinus2Word at hvn_ne2; intro hz; apply hvn_ne2
    have := congrArg (· - 2#64) hz; simpa [BitVec.add_sub_cancel] using this
  have hvn_bne2 : (vnWord + 2#64 != 0#64) = true := bne_iff_ne.mpr hvn_add2
  unfold ptsToU64; rw [← ha798]; simp only [sepConj_assoc]
  sym_steps
  have hlen_mc : bs320.length = (320#64 : BitVec 64).toNat := hbs320
  sym_call (d.memcpy_ok .full bs320)
  have hsplit_dst : ptsTo ((rb.sp - 0x1380#64) + 0x20#64) .full bs320 =
      (ptsTo ((rb.sp - 0x1380#64) + 0x20#64) .full b16b ∗
        ptsTo ((rb.sp - 0x1380#64) + 0x30#64) .full bs80 ∗ ptsTo ((rb.sp - 0x1380#64) + 0x80#64) .full bs224) := by
    have hc : ((rb.sp - 0x1380#64) + 0x20#64) + 16#64 = (rb.sp - 0x1380#64) + 0x30#64 := by rw [BitVec.add_assoc]; rfl
    have hi : ((rb.sp - 0x1380#64) + 0x30#64) + 80#64 = (rb.sp - 0x1380#64) + 0x80#64 := by rw [BitVec.add_assoc]; rfl
    have hbc : ((rb.sp - 0x1380#64) + 0x30#64).toNat + 304 ≤ 2 ^ 64 := hc ▸ add_ofNat_bound (n1 := 16) (n2 := 304) h20_bnd140
    dsimp [bs320]; rw [ptsTo_append (by rw [List.length_append]; omega), hl16b, hc, ptsTo_append (by omega), hbs80, hi]
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq hsplit_dst) ?_
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (hrec_ch _ h30_bnd50) ?_
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (hrec_in _ h80_bnde0) ?_
  sym_bind_regs rPostMc
  refine reaches_front4 ctx (regsOwn rPostMc) (StackBelow (rb.sp - 0x1380#64) (sn0 - 0x1380))
    (OptPqRatchetInnerPBOwn m.Block ((rb.sp - 0x1380#64) + 0x80#64) .full (some (.v1 w.st.into_pb)))
    (sepConj_mono_right ctx (by sep_frame; exact Entails.rfl)) ?_
  refine hrel.inner_word0 h80_bnde0 fun wInner inBs216 Hin0 hin216 hwInner _ hrec_in0 => ?_
  have hw_ne3 : wInner ≠ nicheMinus3Word := fun hz => by cases hwInner.mp hz
  have hw_add3 : wInner + 3#64 ≠ 0#64 := by
    unfold nicheMinus3Word at hw_ne3; intro hz; apply hw_ne3
    have := congrArg (· - 3#64) hz; simpa [BitVec.add_sub_cancel] using this
  have hw_beq3 : (wInner + 3#64 == 0#64) = false := beq_false_of_ne hw_add3
  unfold ptsToU64
  sym_steps to 0x1bc
  rw [ha798]
  have hpack_vn0 : (ptsTo (rb.sp - 0x1380#64) .full (leBytes64 vnWord) ∗
      ptsTo ((rb.sp - 0x1380#64) + 8#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice b16a 0 16) 0)) ∗
      ptsTo ((rb.sp - 0x1380#64) + 0x18#64) .full (leBytes64 (word64OfBytesLE b8 0)) ∗
      ptsTo ((rb.sp - 0x1380#64) + 0x20#64) .full b16b ∗ Hvn) ⊢
      OptVnWordOwn m.Block (rb.sp - 0x1380#64) vnWord w.vn? := by
    have hrs16 : Carbon.Pure.readSlice b16a 0 16 = b16a := by
      dsimp [Carbon.Pure.readSlice]; rw [List.drop_zero, List.take_of_length_le (by omega)]
    rw [hrs16, leBytes128_word128_eq hl16a, ← hb8_eq]; exact hrec_vn _ hsp0_bnd30
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hpack_vn0 ?_
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (hrec_in0 _ h80_bnde0) ?_
  refine reaches_forget_4th ((rb.sp - 0x1380#64) + 0x790#64) 8 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
  refine reaches_forget_4th ((rb.sp - 0x1380#64) + 0x798#64) 16 (by sep_frame; exact Entails.rfl) ?_ (hlen := hl16a)
  refine reaches_forget_4th ((rb.sp - 0x1380#64) + 0x7a8#64) 8 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
  refine reaches_forget_4th ((rb.sp - 0x1380#64) + 0x7b0#64) 320 (by sep_frame; exact Entails.rfl) ?_ (hlen := hbs320)
  refine reaches_forget_4th ((rb.sp - 0x1380#64) + 0xb50#64) 16 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
  refine reaches_forget_4th ((rb.sp - 0x1380#64) + 0xb60#64) 8 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
  refine reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0xb60#64 0xb68#64 8 0x7b8 0x7c0 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0xb50#64 0xb60#64 16 0x7c0 0x7d0 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x8f0#64 0xb50#64 0x260 0x7d0 0xa30 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x798#64 0x7a8#64 16 8 24 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x790#64 0x798#64 8 24 0x20 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x790#64 0x7b0#64 0x20 320 0x160 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x790#64 0x8f0#64 0x160 0xa30 0xb90 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x160#64 0x790#64 0x630 0xb90 0x11c0 (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs cur1bc
  have hx8_1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64) = 1#32 := rfl
  have hw3_idx : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 idx64)) = mp.index := by
    rw [hidx_eq]; apply BitVec.eq_of_toNat_eq; simp
  by_cases hv1 : mp.version = 1#8
  · rcases hw.htop.hvn with hvn | hvn
    · rw [hvn]
      have hvn0 : OptVnWordOwn m.Block (rb.sp - 0x1380#64) vnWord none ⊢
          ⌜vnWord = vecNoneNicheWord⌝ ∗ OptVnWordOwn m.Block (rb.sp - 0x1380#64) vnWord none := by
        unfold OptVnWordOwn; dsimp only; refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨hb, ht, hw0⟩ => ?_
        refine pure_sepConj_intro_left hw0 (Entails.trans ?_ (sepExists_intro _ tail))
        exact pure_sepConj_intro_left ⟨hb, ht, hw0⟩ Entails.rfl
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hvn0 ?_
      refine reaches_pull_pure_any (vnWord = vecNoneNicheWord) (by sep_frame; exact Entails.rfl) fun hvnw => ?_
      refine reaches_front3 ctx (regsOwn cur1bc) (StackBelow (rb.sp - 0x1380#64) (sn0 - 0x1380)) (sepConj_mono_right ctx (by sep_frame; exact Entails.rfl)) ?_
      have hx25_1 : BitVec.truncate 32 cur138.x25 = 1#32 := by rw [hx25_138, hv1]; rfl
      have hhs : decide (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64) ≤ BitVec.truncate 32 cur138.x25) = true := by rw [hx8_1, hx25_1]; rfl
      have hne : (BitVec.truncate 32 cur138.x25 != BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)) = false := by rw [hx8_1, hx25_1]; rfl
      conv in regsOwn _ => dsimp only [cur1bc]; rw [hvnw]; unfold vecNoneNicheWord
      sym_steps to 0x318; sym_bind_regs cur318; rw [← hvn]
      exact Reaches.mono_pre (by sep_perm)
        (recv_panic_v1_from_318 F K m d statesPanicPhys statesPanicSlots rkPanicPhys rkPanicSlots
          statesPanicSN rkPanicSN abortPre rb cur318 sn0 stateVecPtr sretPtr remPtr dqSt dqMsg
          stateBs msgBs rest1 rest2 w mp idx64 vnWord R_frame physAvail slotsAvail
          hpl hcode_recv hstates_panic hchain_recv_panic h16 hal hbnd hsn16 hsn_md hsn_fpb hsn_sr
          hsn_cf hsn_cae hsn_sp hsn_rkp hw hmsg_lt61 hmp hms_eq hd1 hd2 hw3_idx hrem_ptr hdec_top
          (hbudgets0 ()).1 (hbudgets0 ()).2 hv1 rfl rfl rfl hx22_138 hx21_138 hx24_138 hx23_138 rfl hcase)
    · rw [hvn]; let vn := vnOf w.dir w.authKey
      unfold OptVnWordOwn; dsimp only [vn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      apply Reaches.exists_left; intro cap; apply Reaches.exists_left; intro bufPtr; apply Reaches.exists_left; intro pad
      refine reaches_pull_pure_any ((rb.sp - 0x1380#64).toNat + 0x30 ≤ 2 ^ 64 ∧ pad.length = 4 ∧ vnWord = BitVec.ofNat 64 cap ∧
          vn.authKey.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64)
        (by sep_frame; exact Entails.rfl) fun ⟨hsp0_b, hpad, hvnw, hlen_ak, hcap63, hnz_ak, hbuf_ak⟩ => ?_
      refine reaches_front3 ctx (regsOwn cur1bc) (StackBelow (rb.sp - 0x1380#64) (sn0 - 0x1380)) (sepConj_mono_right ctx (by sep_frame; exact Entails.rfl)) ?_
      have hpack_vn_some : (ptsToU64 (rb.sp - 0x1380#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 ((rb.sp - 0x1380#64) + 8#64) .full bufPtr ∗
          ptsToU64 ((rb.sp - 0x1380#64) + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
          (if cap = 0 then emp else ptsTo bufPtr .full vn.authKey ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗ m.Block bufPtr cap) ∗
          OptChainParamsPBOwn ((rb.sp - 0x1380#64) + 0x18#64) .full vn.chainParams ∗
          ptsTo ((rb.sp - 0x1380#64) + 0x24#64) .full (leBytes32 vn.direction) ∗
          ptsTo ((rb.sp - 0x1380#64) + 0x28#64) .full (leBytes32 vn.minVersion) ∗
          ptsTo ((rb.sp - 0x1380#64) + 0x2c#64) .full pad) ⊢
          OptVnWordOwn m.Block (rb.sp - 0x1380#64) vnWord (some vn) := by
        unfold OptVnWordOwn ptsToU32; dsimp only
        refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
        refine Entails.trans ?_ (sepExists_intro _ pad)
        exact pure_sepConj_intro_left ⟨hsp0_b, hpad, hvnw, hlen_ak, hcap63, hnz_ak, hbuf_ak⟩ Entails.rfl
      have hx20_beq : (BitVec.ofNat 64 cap + 1#64 == 0#64) = false := beq_false_of_ne (add_one_ne_zero_of_ne_niche (by
        intro hz; have hto : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hz] at hto; unfold vecNoneNicheWord at hto; simp at hto; omega))
      have hx25_1 : BitVec.truncate 32 cur138.x25 = 1#32 := by rw [hx25_138, hv1]; rfl
      have hmin_br : decide (BitVec.truncate 32 cur138.x25 < BitVec.zeroExtend 32 ((Carbon.Pure.readSlice (leBytes32 (vnOf w.dir w.authKey).minVersion) 0 1).getD 0 0#8)) = false := by rw [hx25_1]; rfl
      conv in regsOwn _ => dsimp only [cur1bc]; rw [hvnw]
      unfold ptsToU32; sym_steps to 0x1e0
      conv in regsOwn _ => try rw [hx8_1]; try rw [hx25_1]
      sym_steps to 0x318; sym_bind_regs cur318
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hpack_vn_some ?_; rw [← hvn]
      exact Reaches.mono_pre (by sep_perm)
        (recv_panic_v1_from_318 F K m d statesPanicPhys statesPanicSlots rkPanicPhys rkPanicSlots
          statesPanicSN rkPanicSN abortPre rb cur318 sn0 stateVecPtr sretPtr remPtr dqSt dqMsg
          stateBs msgBs rest1 rest2 w mp idx64 vnWord R_frame physAvail slotsAvail
          hpl hcode_recv hstates_panic hchain_recv_panic h16 hal hbnd hsn16 hsn_md hsn_fpb hsn_sr
          hsn_cf hsn_cae hsn_sp hsn_rkp hw hmsg_lt61 hmp hms_eq hd1 hd2 hw3_idx hrem_ptr hdec_top
          (hbudgets0 ()).1 (hbudgets0 ()).2 hv1 rfl rfl rfl hx22_138 hx21_138 hx24_138 hx23_138 rfl hcase)
  · cases hcase with
    | v1States _ hv1' => exact absurd hv1' hv1
    | v1Chain _ _ _ _ hv1' => exact absurd hv1' hv1
    | greater hgt hvn hcf hrk_pan =>
      obtain ⟨hphys, hslots⟩ := hbudgets1 ()
      simp only [hv1, ↓reduceIte, topPb] at hphys hslots
      rw [hvn] at hphys hslots hcf ⊢; rw [hcf] at hphys hslots; dsimp only at hphys hslots
      let vn := vnOf w.dir w.authKey
      obtain ⟨h2c0_nz, h2c0_al, h2c0_bnd⟩ := spF_off_ok 0x2c0 0x58 h16 hal hbnd
      obtain ⟨h30_nz, h30_al, _⟩ := spF_off_ok 0x30 0x50 h16 hal hbnd
      obtain ⟨_, _, h790_bnd58⟩ := spF_off_ok 0x790 0x58 h16 hal hbnd
      obtain ⟨hb50_nz, hb50_al, hb50_bnd58⟩ := spF_off_ok 0xb50 0x58 h16 hal hbnd
      have h790_bnd20 : ((rb.sp - 0x1380#64) + 0x790#64).toNat + 0x20 ≤ 2 ^ 64 := (spF_off_ok 0x790 0x20 h16 hal hbnd).2.2
      have hw3_orr : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 idx64)) = mp.index := by simpa using hw3_idx
      have h25c : ∀ (cur25c : MachineRegs) (w0 : BitVec 64) (chBs80 : List (BitVec 8)) (Hch0 R_g : SepProp) (paG saG : Nat),
          cur25c.sp = rb.sp - 0x1380#64 → cur25c.x29 = fp → cur25c.x19 = sretPtr →
          cur25c.x8 = w0 → cur25c.x21 = idx64 → cur25c.x22 = (rb.sp - 0x1380#64) + 0xb50#64 →
          cur25c.x27 = (rb.sp - 0x1380#64) + 0x790#64 → cur25c.x28 = (rb.sp - 0x1380#64) + 0x2c0#64 →
          chBs80.length = 80 →
          (∀ dst : BitVec 64, dst.toNat + 0x58 ≤ 2 ^ 64 → (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full chBs80 ∗ Hch0) ⊢ ChainOwn m.Block dst .full w.chE) →
          rkPanicPhys w.chE 0#64 mp.index ≤ paG → rkPanicSlots w.chE 0#64 mp.index ≤ saG →
          Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x25c#64)
            (ctx ∗ regsOwn cur25c ∗ StackBelow (rb.sp - 0x1380#64) (sn0 - 0x1380) ∗
              ptsTo ((rb.sp - 0x1380#64) + 0xb58#64) .full chBs80 ∗ Hch0 ∗
              ptsToUninit ((rb.sp - 0x1380#64) + 0x2c0#64) 0x58 ∗
              ptsToUninit ((rb.sp - 0x1380#64) + 0x790#64) 0x160 ∗
              ptsToUninit ((rb.sp - 0x1380#64) + 0x12f0#64) 0x30 ∗
              m.Heap paG saG ∗ abortPre ∗ R_g) (fun _ => ⌜False⌝) := by
        intro cur25c w0 chBs80 Hch0 R_g paG saG hsG hx29G hx19G hx8G hx21G hx22G hx27G hx28G hbs80G hrecG hpaG hsaG
        rw [ptsTo_80_chain_split (rb.sp - 0x1380#64) 0xb58#64 0xb68#64 0xb70#64 0xb80#64 0xb90#64 0xba0#64 hbs80G,
            split_uninit_off (rb.sp - 0x1380#64) 0x2c0#64 0x2c8#64 8 80 0x58,
            split_uninit_off (rb.sp - 0x1380#64) 0x2c8#64 0x2d8#64 16 64 80,
            split_uninit_off (rb.sp - 0x1380#64) 0x2d8#64 0x2e0#64 8 56 64,
            split_uninit_off (rb.sp - 0x1380#64) 0x2e0#64 0x300#64 32 24 56,
            split_uninit_off (rb.sp - 0x1380#64) 0x300#64 0x310#64 16 8 24,
            split_uninit_off (rb.sp - 0x1380#64) 0x12f0#64 0x1300#64 16 32 0x30,
            split_uninit_off (rb.sp - 0x1380#64) 0x790#64 0x7b0#64 0x20 0x140 0x160]
        conv in regsOwn _ => rw [show cur25c = { cur25c with
            sp := rb.sp - 0x1380#64, x29 := fp, x19 := sretPtr, x8 := w0,
            x22 := (rb.sp - 0x1380#64) + 0xb50#64, x27 := (rb.sp - 0x1380#64) + 0x790#64,
            x28 := (rb.sp - 0x1380#64) + 0x2c0#64 } by
          cases cur25c; dsimp [fp] at hsG hx29G hx19G hx8G hx22G hx27G hx28G ⊢
          subst hsG hx29G hx19G hx8G hx22G hx27G hx28G; rfl]
        have ha_x22_8 : ((rb.sp - 0x1380#64) + 0xb50#64) + 8#64 = (rb.sp - 0x1380#64) + 0xb58#64 := by rw [BitVec.add_assoc]; rfl
        have ha_x28_8 : ((rb.sp - 0x1380#64) + 0x2c0#64) + 8#64 = (rb.sp - 0x1380#64) + 0x2c8#64 := by rw [BitVec.add_assoc]; rfl
        have hfp30 := hfp_sub 0x30#64 0x12f0#64 rfl
        rw [← ha_x22_8, ← ha_x28_8, ← hfp30]; simp only [sepConj_assoc]
        sym_steps
        rw [ha_x22_8, ha_x28_8, hfp30, ptsTo_pair128 ((rb.sp - 0x1380#64) + 0x2e0#64),
            show ((rb.sp - 0x1380#64) + 0x2e0#64) + 16#64 = (rb.sp - 0x1380#64) + 0x2f0#64 by rw [BitVec.add_assoc]; rfl, hx21G]
        refine reaches_front3 ctx (regsOwn _) (StackBelow (rb.sp - 0x1380#64) (sn0 - 0x1380)) (sepConj_mono_right ctx (by sep_frame; exact Entails.rfl)) ?_
        have hbs_dst : (ptsTo ((rb.sp - 0x1380#64) + 0x2c0#64) .full (leBytes64 w0) ∗
            ptsTo ((rb.sp - 0x1380#64) + 0x2c8#64) .full (leBytes128 (word128OfBytesLE chBs80 0)) ∗
            ptsTo ((rb.sp - 0x1380#64) + 0x2d8#64) .full (leBytes64 (word64OfBytesLE chBs80 16)) ∗
            ptsTo ((rb.sp - 0x1380#64) + 0x2e0#64) .full (leBytes128 (word128OfBytesLE (chBs80.drop 24) 0)) ∗
            ptsTo ((rb.sp - 0x1380#64) + 0x2f0#64) .full (leBytes128 (word128OfBytesLE (chBs80.drop 24) 16)) ∗
            ptsTo ((rb.sp - 0x1380#64) + 0x300#64) .full (leBytes128 (word128OfBytesLE (chBs80.drop 24) 32)) ∗
            ptsTo ((rb.sp - 0x1380#64) + 0x310#64) .full (leBytes64 (word64OfBytesLE (chBs80.drop 24) 48)) ∗ Hch0) ⊢
            ChainOwn m.Block ((rb.sp - 0x1380#64) + 0x2c0#64) .full w.chE := by
          have h80 := (ptsTo_80_chain_split (rb.sp - 0x1380#64) 0x2c8#64 0x2d8#64 0x2e0#64 0x2f0#64 0x300#64 0x310#64 hbs80G).symm
          sep_rw [Entails.of_eq h80]; rw [← ha_x28_8]; exact Entails.trans (by unfold ptsToU64; sep_perm) (hrecG _ h2c0_bnd)
        refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hbs_dst ?_
        sym_call (hchain_recv_panic ((rb.sp - 0x1380#64) + 0x790#64) ((rb.sp - 0x1380#64) + 0x2c0#64)
          w.chE 0#64 mp.index paG saG hw.htop.hok hw.hsmall)
        exact reaches_false_of_call
      unfold OptVnWordOwn; dsimp only [vn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      apply Reaches.exists_left; intro cap; apply Reaches.exists_left; intro bufPtr; apply Reaches.exists_left; intro pad
      refine reaches_pull_pure_any ((rb.sp - 0x1380#64).toNat + 0x30 ≤ 2 ^ 64 ∧ pad.length = 4 ∧ vnWord = BitVec.ofNat 64 cap ∧
          vn.authKey.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64)
        (by sep_frame; exact Entails.rfl) fun ⟨_, hpad, hvnw, hlen_ak, hcap63, hnz_ak, hbuf_ak⟩ => ?_
      refine reaches_front3 ctx (regsOwn cur1bc) (StackBelow (rb.sp - 0x1380#64) (sn0 - 0x1380)) (sepConj_mono_right ctx (by sep_frame; exact Entails.rfl)) ?_
      have hx20_beq : (BitVec.ofNat 64 cap + 1#64 == 0#64) = false := beq_false_of_ne (add_one_ne_zero_of_ne_niche (by
        intro hz; have hto : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hz] at hto; unfold vecNoneNicheWord at hto; simp at hto; omega))
      have hv_mod : mp.version.toNat % 4294967296 = mp.version.toNat := Nat.mod_eq_of_lt (Nat.lt_trans mp.version.isLt (by decide))
      have hmin_br : decide (BitVec.truncate 32 cur138.x25 < BitVec.zeroExtend 32 ((Carbon.Pure.readSlice (leBytes32 (vnOf w.dir w.authKey).minVersion) 0 1).getD 0 0#8)) = false := by
        rw [hx25_138]; change decide (mp.version.zeroExtend 32 < 1#32) = false
        rw [decide_eq_false_iff_not, BitVec.lt_def]; rw [BitVec.lt_def] at hgt
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, hv_mod] at hgt ⊢; omega
      have hgt_le_f : decide (BitVec.truncate 32 cur138.x25 ≤ 1#32) = false := by
        rw [hx25_138, decide_eq_false_iff_not, BitVec.le_def]; rw [BitVec.lt_def] at hgt
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, hv_mod] at hgt ⊢; omega
      have hgt_le : decide (1#32 ≤ BitVec.truncate 32 cur138.x25) = true := by
        rw [hx25_138, decide_eq_true_iff, BitVec.le_def]; rw [BitVec.lt_def] at hgt
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, hv_mod] at hgt ⊢; omega
      conv in regsOwn _ => dsimp only [cur1bc]; rw [hvnw]
      unfold ptsToU32; sym_steps to 0x1e0
      conv in regsOwn _ => try rw [hx8_1]; try rw [hgt_le_f]; try rw [hgt_le]
      sym_steps to 0x1f0; sym_bind_regs cur1f0
      rw [recvScratch160_eq (rb.sp - 0x1380#64)]
      cases hch_opt : w.ch? with
      | some ch0 =>
        have hch0_eq : ch0 = w.chE := by
          rcases hw.htop.hch with h | ⟨h, _⟩ <;> rw [hch_opt] at h <;> injection h
        subst hch0_eq; rw [hch_opt] at hphys hslots hcf; dsimp only [Option.map] at hphys hslots hcf ⊢
        have hfpb_eq : Chain.fromPb w.chE.intoPb = .ok w.chE := hcf
        sep_rw [bring_to_front (OptChainPBOwn m.Block ((rb.sp - 0x1380#64) + 0x30#64) .full (some w.chE.intoPb))]
        unfold OptChainPBOwn ChainPBOwn; dsimp only
        rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro cCap
        rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro cBuf
        simp only [sepConj_assoc]
        refine Reaches.pure_left fun ⟨hcpb_bnd, hclen, hccap112, hcnz, hc_al, hc_bnd⟩ => ?_
        have hc_beq : (BitVec.ofNat 64 cCap + 1#64 == 0#64) = false := beq_false_of_ne (add_one_ne_zero_of_ne_niche (by
          intro hz; have hto : (BitVec.ofNat 64 cCap).toNat = cCap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [hz] at hto; unfold vecNoneNicheWord at hto; simp at hto; omega))
        rw [split_uninit_off (rb.sp - 0x1380#64) 0x790#64 0x7e8#64 0x58 0x108 0x160]
        unfold ptsToU64
        refine reaches_front3 emp (regsOwn cur1f0) (StackBelow (rb.sp - 0x1380#64) (sn0 - 0x1380)) (by sep_frame; exact Entails.rfl) ?_
        rw [emp_sepConj]
        sym_steps
        have hpack_cpb : (ptsTo ((rb.sp - 0x1380#64) + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 cCap)) ∗
            ptsTo ((rb.sp - 0x1380#64) + 0x30#64 + 8#64) .full (leBytes64 cBuf) ∗
            ptsTo ((rb.sp - 0x1380#64) + 0x30#64 + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 w.chE.intoPb.links.length)) ∗
            (if cCap = 0 then emp else LibsignalBinary.Proofs.Spqr.Defs.ChainEpochPBSliceOwn m.Block cBuf .full w.chE.intoPb.links ∗
              (if True then ptsToUninit (cBuf + BitVec.ofNat 64 (w.chE.intoPb.links.length * 112)) ((cCap - w.chE.intoPb.links.length) * 112) ∗ m.Block cBuf (cCap * 112) else emp)) ∗
            SpqrByteVecOwn m.Block ((rb.sp - 0x1380#64) + 0x30#64 + 0x18#64) .full w.chE.intoPb.nextRoot ∗
            ptsTo ((rb.sp - 0x1380#64) + 0x30#64 + 0x30#64) .full (leBytes64 w.chE.intoPb.currentEpoch) ∗
            ptsTo ((rb.sp - 0x1380#64) + 0x30#64 + 0x38#64) .full (leBytes64 w.chE.intoPb.sendEpoch) ∗
            OptChainParamsPBOwn ((rb.sp - 0x1380#64) + 0x30#64 + 0x40#64) .full w.chE.intoPb.params ∗
            ptsToU32 ((rb.sp - 0x1380#64) + 0x30#64 + 0x4c#64) .full w.chE.intoPb.direction) ⊢
            ChainPBOwn m.Block ((rb.sp - 0x1380#64) + 0x30#64) .full w.chE.intoPb := by
          unfold ChainPBOwn ptsToU64; simp only [↓reduceIte]
          refine Entails.trans ?_ (sepExists_intro _ cCap); refine Entails.trans ?_ (sepExists_intro _ cBuf)
          exact pure_sepConj_intro_left ⟨hcpb_bnd, hclen, hccap112, hcnz, hc_al, hc_bnd⟩ Entails.rfl
        sym_bind_regs rPreFpb
        refine reaches_front3 emp (regsOwn rPreFpb) (StackBelow (rb.sp - 0x1380#64) (sn0 - 0x1380)) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hpack_cpb ?_
        rw [emp_sepConj]
        have hfpb_pa : d.chainFromPbPhys w.chE.intoPb ≤ pa := by dsimp [pa]; omega
        have hfpb_sa : d.chainFromPbSlots w.chE.intoPb ≤ sa := by dsimp [sa]; omega
        sym_call (d.chain_from_pb_ok ((rb.sp - 0x1380#64) + 0x30#64) ((rb.sp - 0x1380#64) + 0x790#64) w.chE.intoPb pa sa)
        refine reaches_clamp_budget2_4th m ?_
        rw [hfpb_eq]; dsimp only [ChainResultOwn]; sym_bind_regs rFpb
        refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ ChainOwn m.Block ((rb.sp - 0x1380#64) + 0x790#64) .full w.chE ∗ _)
          (chainOwn_word0_front m.Block h790_bnd58 fun w0 chBs80 Hch0 hw0_ne hbs80G hrec_ch0 => ?_)
        refine reaches_front3 emp (regsOwn rFpb) (StackBelow (rb.sp - 0x1380#64) (sn0 - 0x1380)) (by sep_frame; exact Entails.rfl) ?_
        have ha798' : ((rb.sp - 0x1380#64) + 0x790#64) + 8#64 = (rb.sp - 0x1380#64) + 0x798#64 := by rw [BitVec.add_assoc]; rfl
        have hab58 : ((rb.sp - 0x1380#64) + 0xb50#64) + 8#64 = (rb.sp - 0x1380#64) + 0xb58#64 := by rw [BitVec.add_assoc]; rfl
        rw [emp_sepConj, ha798', ptsTo_80_chain_split (rb.sp - 0x1380#64) 0x798#64 0x7a8#64 0x7b0#64 0x7c0#64 0x7d0#64 0x7e0#64 hbs80G,
            split_uninit_off (rb.sp - 0x1380#64) 0x370#64 0x380#64 16 8 0x18,
            split_uninit_off (rb.sp - 0x1380#64) 0xb50#64 0xb58#64 8 80 0x58,
            split_uninit_off (rb.sp - 0x1380#64) 0xb58#64 0xb68#64 16 64 80,
            split_uninit_off (rb.sp - 0x1380#64) 0xb68#64 0xb70#64 8 56 64,
            split_uninit_off (rb.sp - 0x1380#64) 0xb70#64 0xb80#64 16 40 56,
            split_uninit_off (rb.sp - 0x1380#64) 0xb80#64 0xb90#64 16 24 40,
            split_uninit_off (rb.sp - 0x1380#64) 0xb90#64 0xba0#64 16 8 24]
        unfold ptsToU64
        have hw0_beq : (w0 + 1#64 == 0#64) = false := beq_false_of_ne (add_one_ne_zero_of_ne_niche hw0_ne)
        rw [← ha798', ← hab58]; simp only [sepConj_assoc]
        sym_steps to 0x25c
        rw [ha798', hab58]
        refine reaches_front3 emp (regsOwn _) (StackBelow (rb.sp - 0x1380#64) (sn0 - 0x1380)) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
          (Entails.of_eq (ptsTo_80_chain_split (rb.sp - 0x1380#64) 0x798#64 0x7a8#64 0x7b0#64 0x7c0#64 0x7d0#64 0x7e0#64 hbs80G).symm) ?_
        refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
          (Entails.of_eq (ptsTo_80_chain_split (rb.sp - 0x1380#64) 0xb58#64 0xb68#64 0xb70#64 0xb80#64 0xb90#64 0xba0#64 hbs80G).symm) ?_
        refine reaches_forget_4th ((rb.sp - 0x1380#64) + 0x790#64) 8 (by sep_frame; exact Entails.rfl) ?_ rfl
        refine reaches_forget_4th ((rb.sp - 0x1380#64) + 0x798#64) 80 (by sep_frame; exact Entails.rfl) ?_ hbs80G
        refine reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x790#64 0x798#64 8 80 0x58 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_4th (rb.sp - 0x1380#64) 0x790#64 0x7e8#64 0x58 0x108 0x160 (by sep_frame; exact Entails.rfl) ?_
        rw [emp_sepConj]; sym_bind_regs cur25c
        exact Reaches.mono_pre (by sep_frame; exact Entails.rfl)
          (h25c cur25c w0 chBs80 Hch0 _ (pa - d.chainFromPbPhys w.chE.intoPb) (sa - d.chainFromPbSlots w.chE.intoPb)
            rfl rfl rfl rfl hx21_138 rfl rfl rfl hbs80G hrec_ch0
            (by dsimp [pa] at *; omega) (by dsimp [sa] at *; omega))
      | none =>
        rw [hch_opt] at hphys hslots hcf; dsimp only [Option.map] at hphys hslots hcf ⊢
        have hdir_some : Direction.fromI32? vn.direction = some w.dir := by dsimp [vn, vnOf]; generalize w.dir = dir0; cases dir0 <;> rfl
        have hcp_eq : vn.chainParams = some dparams := rfl; have hak_eq : vn.authKey = w.authKey := rfl
        rw [hdir_some, hcp_eq, hak_eq] at hphys hslots; dsimp only at hphys hslots
        have hnew_eq : Chain.new (spqrHkdfWith F) w.authKey w.dir dparams = .ok w.chE := by
          unfold chainFrom CryptoVerification.LibsignalSpqrV1.chainFromVersionNegotiation at hcf
          dsimp only at hcf; rw [hdir_some, hcp_eq, hak_eq] at hcf; exact hcf
        sep_rw [bring_to_front (OptChainPBOwn m.Block ((rb.sp - 0x1380#64) + 0x30#64) .full none)]
        unfold OptChainPBOwn; dsimp only
        rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro tail72
        simp only [sepConj_assoc]; refine Reaches.pure_left fun ⟨_, _⟩ => ?_
        rw [show ((rb.sp - 0x1380#64) + 0x30#64) + 8#64 = (rb.sp - 0x1380#64) + 0x38#64 by rw [BitVec.add_assoc]; rfl]
        unfold ptsToU64 vecNoneNicheWord
        sym_steps to 0x844
        have hdir_dec : decide (BitVec.truncate 32 1#64 < (vnOf w.dir w.authKey).direction) = false := by dsimp [vnOf]; generalize w.dir = dir0; cases dir0 <;> rfl
        sep_rw [bring_to_front (OptChainParamsPBOwn ((rb.sp - 0x1380#64) + 0x18#64) .full vn.chainParams)]
        rw [hcp_eq]; unfold OptChainParamsPBOwn; dsimp only; simp only [sepConj_assoc]
        refine Reaches.pure_left fun _ => ?_
        have ha1c : ((rb.sp - 0x1380#64) + 0x18#64) + 4#64 = (rb.sp - 0x1380#64) + 0x1c#64 := by rw [BitVec.add_assoc]; rfl
        have ha20 : ((rb.sp - 0x1380#64) + 0x18#64) + 8#64 = (rb.sp - 0x1380#64) + 0x20#64 := by rw [BitVec.add_assoc]; rfl
        dsimp only [vn, vnOf] at hlen_ak; rw [ha1c, ha20, hak_eq] at *
        let Hheap : SepProp := if cap = 0 then emp else
          ptsToUninit (bufPtr + BitVec.ofNat 64 w.authKey.length) (cap - w.authKey.length) ∗ m.Block bufPtr cap
        have hheap_split : (if cap = 0 then emp else ptsTo bufPtr .full w.authKey ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 w.authKey.length) (cap - w.authKey.length) ∗ m.Block bufPtr cap) =
            (ptsTo bufPtr .full w.authKey ∗ Hheap) := by
          dsimp [Hheap]; by_cases hc0 : cap = 0
          · have hw0 : w.authKey = [] := List.eq_nil_of_length_eq_zero (by omega); rw [hw0]; simp [hc0]
          · simp [hc0]
        rw [hheap_split]
        have hldp8 : (ptsTo ((rb.sp - 0x1380#64) + 8#64) .full (leBytes64 bufPtr) ∗
            ptsTo ((rb.sp - 0x1380#64) + 16#64) .full (leBytes64 (BitVec.ofNat 64 w.authKey.length))) =
            ptsTo ((rb.sp - 0x1380#64) + 8#64) .full (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 w.authKey.length)) := by
          have h := ptsToU64_pair_eq ((rb.sp - 0x1380#64) + 8#64) bufPtr (BitVec.ofNat 64 w.authKey.length)
          unfold ptsToU64 at h; rw [show ((rb.sp - 0x1380#64) + 8#64) + 8#64 = (rb.sp - 0x1380#64) + 16#64 by rw [BitVec.add_assoc]; rfl] at h; exact h
        have hldp1c : (ptsToU32 ((rb.sp - 0x1380#64) + 0x1c#64) .full dparams.maxJump ∗
            ptsToU32 ((rb.sp - 0x1380#64) + 0x20#64) .full dparams.maxOooKeys) =
            ptsTo ((rb.sp - 0x1380#64) + 0x1c#64) .full (leBytes32 dparams.maxJump ++ leBytes32 dparams.maxOooKeys) := by
          unfold ptsToU32
          rw [ptsTo_append (addr := (rb.sp - 0x1380#64) + 0x1c#64) (by decide), show (leBytes32 dparams.maxJump).length = 4 from rfl,
              show ((rb.sp - 0x1380#64) + 0x1c#64) + 4#64 = (rb.sp - 0x1380#64) + 0x20#64 by rw [BitVec.add_assoc]; rfl]
        sym_bind_regs cur844
        refine reaches_front3 emp (regsOwn cur844) (StackBelow (rb.sp - 0x1380#64) (sn0 - 0x1380)) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq hldp8) ?_
        refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq hldp1c) ?_
        rw [emp_sepConj]
        sym_steps
        have hx3_dir : BitVec.truncate 32 (BitVec.zeroExtend 64 vn.direction) = w.dir.toI32 := by dsimp [vn, vnOf]; apply BitVec.eq_of_toNat_eq; simp
        have hx4_jmp : BitVec.truncate 32 (BitVec.zeroExtend 64 dparams.maxJump) = dparams.maxJump := by apply BitVec.eq_of_toNat_eq; simp
        have hx5_ooo : BitVec.truncate 32 (BitVec.zeroExtend 64 dparams.maxOooKeys) = dparams.maxOooKeys := by apply BitVec.eq_of_toNat_eq; simp
        have hak_lt63 : w.authKey.length < 2 ^ 63 := by omega
        have hak_bnd : bufPtr.toNat + w.authKey.length ≤ 2 ^ 64 := by omega
        have hcn_pa : d.chainNewPhys w.authKey w.dir dparams ≤ pa := by dsimp [pa]; omega
        have hcn_sa : d.chainNewSlots w.authKey w.dir dparams ≤ sa := by dsimp [sa]; omega
        sym_call (d.chain_new_ok ((rb.sp - 0x1380#64) + 0xb50#64) bufPtr .full w.authKey w.dir dparams pa sa)
        refine reaches_clamp_budget2_4th m ?_
        rw [hnew_eq]; dsimp only [ChainResultOwn]; sym_bind_regs rNew
        refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ ChainOwn m.Block ((rb.sp - 0x1380#64) + 0xb50#64) .full w.chE ∗ _)
          (chainOwn_word0_front m.Block hb50_bnd58 fun w0 chBs80 Hch0 hw0_ne hbs80G hrec_ch0 => ?_)
        refine reaches_front3 emp (regsOwn rNew) (StackBelow (rb.sp - 0x1380#64) (sn0 - 0x1380)) (by sep_frame; exact Entails.rfl) ?_
        rw [emp_sepConj, show ((rb.sp - 0x1380#64) + 0xb50#64) + 8#64 = (rb.sp - 0x1380#64) + 0xb58#64 by rw [BitVec.add_assoc]; rfl]
        unfold ptsToU64
        have hw0_bne : (w0 + 1#64 != 0#64) = true := bne_iff_ne.mpr (add_one_ne_zero_of_ne_niche hw0_ne)
        sym_steps to 0x25c; sym_bind_regs cur25c
        exact Reaches.mono_pre (by sep_frame; exact Entails.rfl)
          (h25c cur25c w0 chBs80 Hch0 _ (pa - d.chainNewPhys w.authKey w.dir dparams) (sa - d.chainNewSlots w.authKey w.dir dparams)
            rfl rfl rfl rfl hx21_138 rfl rfl rfl hbs80G hrec_ch0
            (by dsimp [pa] at *; omega) (by dsimp [sa] at *; omega))

end LibsignalBinary.Proofs.Cli.LinkSpqrPanics3
